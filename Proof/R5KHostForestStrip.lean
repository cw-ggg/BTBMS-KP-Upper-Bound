import R5KHostForestRespond

/-! 在高链的每一相邻列之间付款。前列留在原位，供体多余的头可有可无。
稳定性参照 Bridge.supply_stable，物理读账参照 WideTransfer.scan。 -/
set_option autoImplicit false
noncomputable section
namespace R5KHostForest.Wire
open BTBMS QB.History.Phys R5KLowerRestart R5KLowerGap
open R5KLowerPrice R5KLowerPrice.Bridge
open R5KWideTransfer Route FairRun

def chain (n : ℕ) : BTBMS.Std := ⟨strip n,(gate.reach.then_pos (.single (issue n))).reach.std (.seed 4)⟩
abbrev cols (n : ℕ) := (strip n).cols

theorem len (n : ℕ) : (cols n).length = n+1 := by simp [cols,strip,Tree.cols]

theorem stable (n : ℕ) : Stable (cols n) [] n := by
  unfold Stable rawFrame
  rw [len]
  refine ⟨by simp [R4Validity.columns,Tree.cols,len],by omega,?_,?_,.inl ⟨rfl,rfl⟩⟩
  · simp [R4Validity.columns,Tree.cols,cols,strip,R4Validity.col_nil]
  intro i hi l
  obtain _|i := i
  · omega
  have lt : i<n := by omega
  exact ⟨R4Validity.col (stripCol i),by simp [R4Validity.columns,Tree.cols,cols,strip,lt],
    R4Validity.enc (price (i+1) 7),[],by rw [R4Validity.entries]; rfl,
    R4Validity.col [(i+1,.node [[(i+2,.empty)]])],_,_,[],
    by rw [R4Validity.columns]; rfl,by rw [R4Validity.entries]; rfl⟩

theorem beginAt (n : ℕ) : strip (n+1) = frame (cols n) [] n (R5KLowerPrice.top (cols n).length) := by
  rw [len]
  have e : Tree.node (R5KLowerPrice.top (n+1)) = price (n+1) 7 := by
    unfold R5KLowerPrice.top single glyph
    rw [digits,digits,if_neg (by omega),show n+1+2+5-(n+1+2)=5 by omega]
    rfl
  simp [frame,cols,strip,List.range_succ,stripCol,e,Tree.cols]

theorem lower (n : ℕ) : NonemptyReach (strip (n+1))
    (.node (cols n ++ [control (stackCol n) n])) := by
  have s := (chain (n+1)).property
  change IsStd (strip (n+1)) at s
  rw [beginAt] at s ⊢
  have t := Site.beginMove.extend (stable n) (single_heads _ _) s
  have e : Tree.node (single (n+1) (n+1+2+5)) = price (n+1) 6 := by
    unfold single glyph
    rw [digits,digits,if_neg (by omega),show n+1+2+4-(n+1+2)=4 by omega]
    rfl
  rw [len,out,e] at t
  rw [len]
  exact t

def donor (n : ℕ) :=
  let H := (cols n).getD n []
  H.drop (rootAppendingStart H n (control (stackCol n) n) (n+1))

def line (n i : ℕ) : Column := stackCol (n+i) ++
  (donor n).map fun x => (x.1,Tree.map (shiftVal n (i+1)) x.2)

def emit (n k : ℕ) : Forest := .node (cols n ++ (List.range k).map (line n))

theorem write (n k : ℕ) (Z : Forest) :
    (iterDown (QB.History.Phys.stage n 1 (stackCol n) (donor n) []) k Z).cols =
    (List.range k).map (line n) ++ Z.cols := by
  induction k generalizing Z with
  | zero => rfl
  | succ k ih =>
    rw [iterDown,ih,List.range_succ,List.map_append,List.append_assoc]
    have eq : Tree.mapCol (shiftVal n k) (stackCol n) = stackCol (n+k) := by
      simp [stackCol,price,Tree.mapCol,Tree.map,Tree.mapCols,shiftVal,Tree.empty,List.replicate_succ,show n ≤ n+1+1 by omega,show n ≤ n+1+2 by omega]
      omega
    simp only [QB.History.Phys.stage,Tree.cols,Nat.add_sub_cancel,mul_one,eq,List.map_nil,
      List.nil_append,List.map_singleton,List.singleton_append,line]

theorem reach (n k : ℕ) : NonemptyReach (strip (n+1)) (emit n k) := by
  have h := R5KCollapse.outer_raw (D:=cols n) (c:=n) (by rw [len]; omega) k (stackCol n)
  dsimp only at h
  rw [len,Nat.add_sub_cancel_left,List.drop_eq_nil_of_le (len n).le] at h
  change expand _ _ = some (.node (cols n ++
    (iterDown (QB.History.Phys.stage n 1 (stackCol n) (donor n) []) k .empty).cols)) at h
  rw [write,show Tree.empty.cols = ([] : List Column) from rfl,List.append_nil] at h
  exact (lower n).reach.then_pos (.single h)

end R5KHostForest.Wire
