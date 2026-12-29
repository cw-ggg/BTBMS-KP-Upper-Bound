import R5KFairOverflowResult
set_option autoImplicit false
noncomputable section
namespace R5KVarySeed
open BTBMS R5KLowerRestart R5KLowerRestart.Inner R5KLowerGap
open R5KLowerPrice.Bridge (Site)
variable {i : ℕ}

theorem letterCmp (i v a : ℕ) : Tree.cmp keyLabelCmp (letter i v a) (letter i v (a+1)) = .lt := by
  let s : Site i i := ⟨id,strictMono_id,fun _ h => h⟩
  have eq (a : ℕ) : relKey i (s.symbol (i+v) a) = letter i v a := by
    rw [s.symKey]; exact unit _
  rw [← eq,← eq]
  exact (relKey_lt_iff ..).mpr (R5KLowerPrice.mono _ (s.inc (by omega) (Nat.lt_succ_self a)))

def lines (i : ℕ) (W : Word) (v : ℕ) : List R5KFairLevels.Line := (W.zipIdx v).map fun r =>
  r.1.map fun e => ((true,e.1+1),letter i r.2 e.2)

theorem cmp (i : ℕ) (W U V : Word) (len : 0 < W.length) :
    Inner.print i (W ++ U) < Inner.print i (W ++ V) ↔
    Tree.cmpCols keyLabelCmp (lines i U (2+(W.drop 1).length))
      (lines i V (2+(W.drop 1).length)) = .lt := by
  rw [Key.lt_iff_keyCmp]
  simp only [Inner.print,List.drop_append_of_le_length len,List.zipIdx_append,List.map_append,
    keyCmp,Tree.cmp,Tree.cmpCols,Tree.cmpCol_self,Ordering.eq_then,R5KFairLevels.dropPrefix]
  rfl

theorem cheaper {k : ℕ} {U : Word} (i : ℕ) (len : 0 < U.length) (P : Row) (c : ℕ) (R B : Row) (T : Word) :
    Inner.print i (U ++ (P ++ (c,k)::R)::T) < Inner.print i (U ++ [P ++ (c,k+1)::B]) := by
  apply (cmp _ _ _ _ len).mpr
  simp only [lines,List.zipIdx_cons,List.zipIdx_nil,List.map_cons,List.map_nil,Tree.cmpCols]
  induction P with
  | nil => simp [Tree.cmpCol,keyLabelCmp,letterCmp]
  | cons x P ih => simpa [Tree.cmpCol,Tree.cmp_self,keyLabelCmp] using ih

theorem extend {U : Word} (i : ℕ) (len : 0 < U.length) (R : Row) (T : Word) :
    Inner.print i U < Inner.print i (U ++ R::T) := by
  simpa only [List.append_nil] using (cmp i U [] (R::T) len).mpr rfl

theorem prefix_le {U : Word} (i : ℕ) (len : 0 < U.length) (T : Word) :
    Inner.print i U ≤ Inner.print i (U ++ T) := by
  cases T with
  | nil => simp
  | cons R T => exact (extend i len R T).le

theorem erase {U T : Word} (h : History i (U ++ T)) (l : 2 ≤ U.length) : History i U := by
  induction T using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton t r ih =>
    rw [← List.append_assoc] at h
    exact ih (.drop h (by simp; omega))

theorem scopeKey (i : ℕ) (X : Word) : Scoped i (Inner.print i X) := by
  let s : Site i i := ⟨id,strictMono_id,fun _ h => h⟩
  have e := s.wordKey X
  change R5KLowerPrice.key _ _ = rename id _ at e
  rw [unit] at e
  rw [← e]
  intro f g h
  unfold R5KLowerPrice.key
  rw [relKey_eq_map,Scan.treeMap_map,Scan.treeMap_map]
  congr 1
  funext x
  apply h
  simp [relLabel]; split <;> simp_all

def ladder (i n : ℕ) : Word := [] :: (List.range (n+1)).map fun u => [(u,i+4)]

theorem ladder_history (i n : ℕ) : History i (ladder i n) := by
  have g := History.cut (i:=i) (W:=[[]]) (P:=[]) (c:=0) (a:=i+5) (B:=[]) (b:=i+4) (n:=n+1)
    .start (by decide) (by omega) (by simp) (by omega)
  simpa [ladder,blocks,push,QB.shift,List.map_eq_flatMap] using g

theorem ladder_key (i n : ℕ) : Inner.print i (ladder i n) = J n := by
  rw [← R5KLowerPrice.Bridge.ladder_key]
  simp [Inner.print,ladder,R5KLowerPrice.Bridge.ladder,List.zipIdx_map,List.map_map,
    Function.comp_def,letter]

theorem ladder_next (i n : ℕ) : ladder i (n+1) = ladder i n ++ [[(n+1,i+4)]] := by
  unfold ladder
  rw [List.range_succ,List.map_append]; rfl

#print axioms ladder_key
#print axioms letterCmp
end R5KVarySeed
