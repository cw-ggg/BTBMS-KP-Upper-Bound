import R5KWideSeedLimit

/-! 在 ready 之上生成任意长高价物理链。这里不扩大原生价格类型。 -/
set_option autoImplicit false
noncomputable section
namespace R5KWideTransfer
open BTBMS QB.History.Phys R5KLowerRestart R5KLowerGap
open R5KLowerPrice R5KLowerPrice.Bridge R5KWideSeed

abbrev high : Forest := .node [[],[(0,price 1 7),(0,.empty)]]

def highPath := R5KLowerGap.address.take 19 ++ [7]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
theorem begin : follow (seed 4) highPath = some (frame [[]] [] 0 (single 1 (1+2+7))) := by
  apply follow_raw _ (.seed 4)
  rw [R4Validity.enc_seed]
  change TBMSY.BTBMS.NER.Raw.walk _ _ = some (R4Validity.enc (.node [[],[(0,price 1 8)]]))
  simp only [price,R4Validity.enc_node,List.map_cons,List.map_nil,R4Validity.col,R4Validity.cell,
    R4Validity.enc_empty,List.replicate_succ,List.replicate_zero]
  decide +kernel

theorem gate : NonemptyReach (seed 4) high := by
  let s : Bridge.Site 0 1 := ⟨id,strictMono_id,by simp⟩
  have g : RowsAt 0 [[],[(0,7)]] := by
    rintro (_|_|k) R h <;> simp at h
    · subst R; exact ⟨by simp [Desc],.inl ⟨rfl,rfl⟩⟩
    subst R; exact ⟨by simp [Desc],.inr ⟨_,_,_,rfl,rfl⟩⟩
  have mv : Move 1 (single 1 (1+2+7)) (single 1 (1+2+6)) := by
    rw [← s.beginPrice _ (by decide),← s.beginPrice _ (by decide)]
    exact s.cut (D:=[[]]) (P:=[]) (c:=0) (a:=7) (b:=6) (R:=[]) g (by decide) (by decide) 0
  exact (show Reach _ _ from ⟨_,begin⟩).then_pos (Move.extend (O:=[[]]) mv seed_stable (single_heads 1 _)
    (follow_std (.seed 4) begin))

def stripCol (i : ℕ) : Column := [(i,price (i+1) 7)]
def strip (n : ℕ) : Forest := .node ([] :: (List.range n).map stripCol)

private def generate (i : ℕ) (Z : Forest) : Forest :=
  .node (Tree.mapCol (shiftVal 0 (i-1)) [(0,price 1 7)] :: Z.cols)

private theorem emitted (n : ℕ) (Z : Forest) :
    (iterDown generate n Z).cols = (List.range n).map stripCol ++ Z.cols := by
  induction n generalizing Z with
  | zero => rfl
  | succ n ih =>
    rw [iterDown,ih,List.range_succ,List.map_append,List.append_assoc]
    simp [generate,stripCol,price,Tree.cols,Tree.mapCol,Tree.map,Tree.mapCols,shiftVal,
      Tree.empty,List.replicate_succ,Nat.add_comm]; omega

theorem issue (n : ℕ) : expand high n = some (strip n) := by
  simp [high,strip,expand,tailLayer,tailLayerCols,tailLayerCol,Tree.cols,Tree.empty,isSpecial,rootLayer,
    rootLayerAux,rootAt,skipLayers,tailNum,leftCount,lastEntry?,rootAppendingStart,scanCount,
    replaceAt,ascendReplace,Tree.mapCol]
  change (iterDown generate n Tree.empty).cols = _
  rw [emitted]; simp [Tree.empty,Tree.cols]

theorem above (n : ℕ) : ready < strip (n+1) := by
  rw [strip,List.range_succ_eq_map,List.map_cons]
  rfl

theorem wire {i n : ℕ} (l : i < n) : Pointer (strip n) Price.top.key (i+1) i := by
  refine ⟨stripCol i,price (i+1) 7,by simp [strip,Tree.cols,l],List.mem_cons_self,
    Nat.lt_succ_self _,?_⟩
  change relKey 1 (price 1 6) ≤ _
  rw [fixedPrice, fixedPrice (i+1)]
  exact le_of_lt (by decide +kernel)

#print axioms gate
#print axioms wire
end R5KWideTransfer
