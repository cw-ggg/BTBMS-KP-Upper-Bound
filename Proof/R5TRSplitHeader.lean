import R5TRSplit
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRSplit
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section

def spool (l : List Entry) := l.flatMap fun e => (e.1+2) :: (tapes (encode e.2)).1 ++ [0]

theorem spooled (c : Column) : (tapes (encode c)).2 = spool c.entries := by
  cases c with
  | nil => exact congrArg Prod.snd tapes_zero
  | snoc c k H => rw [row_snoc,spooled c,Column.entries]; simp [spool]

theorem firstOne (H : Expr) (h : H ≠ .nil) : ∃ v, (tapes (encode H)).1 = 1 :: v := by
  rw [flatten]
  have ne : H.columns ≠ [] := by cases H <;> simp_all [Expr.columns]
  cases eq : H.columns with
  | nil => exact (ne eq).elim
  | cons a l => simp [flat]

theorem front {H : Expr} {l r n : ℕ} (p : l < r) (q : r ≤ H.columns.length)
    (g : lead (source H l) = n + 1) :
    let c := source H l
    let y := (tapes (encode (portion H l r))).1
    let k := c.entries.head?.getD (0,.nil)
    (k.2 ≠ .nil → y[2]?.getD 0 = 1) ∧
    (k.2 = .nil → y[2]?.getD 0 = 0 ∧
      (cut c = [] → y[3]?.getD 0 = 0) ∧
      (cut c ≠ [] → y[3]?.getD 0 = ((cut c).head?.getD (0,.nil)).1+2)) := by
  have e : (portion H l r).columns = source H l :: (H.columns.take r).drop (l+1) := by
    rw [portion,TBMSY.Band.list_columns,List.drop_eq_getElem_cons (by simp; omega),
      source,List.getElem?_eq_getElem (p.trans_le q),List.getElem_take]; rfl
  dsimp only
  rw [flatten,e]
  simp only [flat,List.flatMap_cons,spooled,cut_drop,skip]
  unfold lead at g
  cases he : (source H l).entries with
  | nil => simp [he] at g
  | cons e l =>
    obtain ⟨a,B⟩ := e
    by_cases h : B = .nil
    · subst B
      cases l <;> simp [spool,show encode Expr.nil = 0 from rfl,tapes_zero]
    obtain ⟨v,w⟩ := firstOne B h
    simp [spool,w,h]

section
variable {N : Type} [LinearOrder N] [Zero N] {P : ℕ → N → N → Prop} (B : RawModel P)

abbrev two := B.S (B.S B.zero)
abbrev three := B.S (two B)
def Front (H l r n : N) :=
  let c := readCol B H l
  let y := part B H l r
  l < r → ¬width B H < r → parentAt B H l = B.S n →
    (¬top B c = B.zero → raw B y (two B) = B.S B.zero) ∧
    (top B c = B.zero → raw B y (two B) = B.zero ∧
      (program pr_cut B c = B.zero → raw B y (three B) = B.zero) ∧
      (¬program pr_cut B c = B.zero → raw B y (three B) = B.S (B.S (B.left (answer B c)))))
end

variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)

theorem frontAt (facts : Facts M) (H l r n : M.N) : Front R H l r n := by
  have tr := transfer facts R (P:=fun B z => Front B (B.left z) (B.left (B.right z))
      (B.left (B.right (B.right z))) (B.right (B.right (B.right z))))
    (by unfold Front; dsimp only; track_pr) (by
      intro z
      unfold Front readCol part parentAt width top raw three two answer
      dsimp only
      action_std
      have ce (a : Entry) : U.left (encode a) = a.1 := lPair _ (encode a.2)
      have empty (x : Expr) : encode x = 0 ↔ x = .nil := encode_injective.eq_iff (b:=Expr.nil)
      have nil (x : List Entry) : encode x = 0 ↔ x = [] := encode_injective.eq_iff (b:=([] : List Entry))
      simp only [empty,nil,ce]
      intro a b c
      exact front a (not_lt.mp b) c)
    (R.pair H (R.pair l (R.pair r n)))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr
end
end R5TRSplit
