import R5TRLastWordBody
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRLastWord
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback R5TRSplit
open Primrec (fst snd const)
noncomputable section
open R5TRPropagate (entry limit)

def spliceRoot (c : Column) (j : ℕ) (B : Expr) :=
  Expr.ofColumns (Column.ofEntries (c.entries.drop j) :: B.columns)

theorem pr_spliceRoot : Primrec (fun z : Column × ℕ × Expr => spliceRoot z.1 z.2.1 z.2.2) :=
  pr_ofColumns.comp (Primrec.list_cons.comp
    (pr_ofEntries.comp (Primrec.list_drop.comp (fst.comp snd) (pr_entries.comp fst)))
    (pr_columns.comp (snd.comp snd)))

theorem entries (l : List Entry) : (Column.ofEntries l).entries = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    unfold Column.ofEntries at *
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,Column.entries,ih]

theorem tape (c : Column) (j : ℕ) (B : Expr) :
    (tapes (encode (spliceRoot c j B))).1 = 1 :: (spool (c.entries.drop j) ++ 0 :: (tapes (encode B)).1) := by
  rw [flatten,spliceRoot,TBMSY.Band.list_columns,flatten]
  simp [flat,spooled,entries]

theorem pr_remain : Primrec (fun z : Column × ℕ => (spool (z.1.entries.drop z.2)).length) := by
  refine (Primrec.list_length.comp (pr_row.comp (Primrec.encode.comp (pr_ofEntries.comp
    (Primrec.list_drop.comp snd (pr_entries.comp fst)))))).of_eq ?_
  intro z; rw [spooled,entries]

section
variable {N : Type} [LinearOrder N] [Zero N] {P : ℕ → N → N → Prop} (R : RawModel P)
abbrev cutRoot (c j B : N) := program pr_spliceRoot R (R.pair c (R.pair j B))
abbrev remLen (c j : N) := program pr_remain R (R.pair c j)
def Measure (c j B i : N) :=
  let T := cutRoot R c j B
  let r := remLen R c j
  width R T = R.S (width R B) ∧
  len R T = R.S (R.S (add R r (len R B))) ∧
  raw R T R.zero = R.S R.zero ∧ raw R T (R.S r) = R.zero ∧
  raw R T (R.S (R.S (add R r i))) = raw R B i ∧
  entry R (readCol R T R.zero) i = entry R c (add R j i) ∧
  (entry R c j = R.zero → r = R.zero)
end
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
theorem measure (facts : Facts M) (c j B i : M.N) : Measure R c j B i := by
  have t := transfer facts R (P:=fun A z => Measure A (A.left z) (A.left (A.right z))
      (A.left (A.right (A.right z))) (A.right (A.right (A.right z))))
    (by unfold Measure entry; dsimp only; track_pr) (by
      intro z
      unfold Measure cutRoot raw width remLen len add entry readCol
      action_std
      generalize U.left z = c
      generalize U.left (U.right z) = j
      generalize U.left (U.right (U.right z)) = B
      generalize U.right (U.right (U.right z)) = i
      rw [←encode_ofNat (α:=Expr) B]
      simp only [ofNat_encode,tape]
      simp only [spliceRoot,TBMSY.Band.list_columns,List.length_cons,
        List.length_append,entries,List.getElem?_cons_zero,Option.getD_some,List.getElem?_drop]
      refine ⟨trivial,by omega,trivial,?_,?_,trivial,?_⟩
      · rw [List.getElem?_cons_succ,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
      · rw [List.getElem?_cons_succ,List.getElem?_append_right (by omega),Nat.add_assoc,Nat.add_sub_cancel_left]; rfl
      intro h
      have k : (ofNat Column c).entries[j]? = none := h
      rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp k)]; rfl)
    (R.pair c (R.pair j (R.pair B i)))
  simp only [R.left_pair,R.right_pair] at t
  exact t
end
end R5TRLastWord
