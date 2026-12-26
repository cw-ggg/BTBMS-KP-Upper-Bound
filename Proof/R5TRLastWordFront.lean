import R5TRLastWordOrder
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
section
variable {N : Type} [LinearOrder N] [Zero N] {P : ℕ → N → N → Prop} (R : RawModel P)
def Prefix (c j B k H i : N) :=
  let T := cutRoot R c j B
  entry R c j = R.S (R.pair k H) →
    raw R T (R.S R.zero) = R.S (R.S k) ∧
    (H = R.zero → raw R T (two R) = R.zero ∧
      raw R T (R.S (R.S (R.S i))) = raw R (cutRoot R c (R.S j) B) (R.S i)) ∧
    (¬H = R.zero → raw R T (two R) = R.S R.zero)
end

theorem frontNat (c : Column) (j : ℕ) (B : Expr) (k : ℕ) (H : Expr) (i : ℕ)
    (h : c.entries[j]? = some (k,H)) :
    let T := (tapes (encode (spliceRoot c j B))).1
    T[1]?.getD 0 = k+2 ∧
    (H = Expr.nil → T[2]?.getD 0 = 0 ∧
      T[i+3]?.getD 0 = (tapes (encode (spliceRoot c (j+1) B))).1[i+1]?.getD 0) ∧
    (H ≠ Expr.nil → T[2]?.getD 0 = 1) := by
  obtain ⟨e,g⟩ := List.getElem?_eq_some_iff.mp h
  rw [tape,tape,List.drop_eq_getElem_cons e,g]
  refine ⟨rfl,?_,?_⟩
  · rintro rfl
    simp [spool,show encode Expr.nil = 0 from rfl,tapes_zero]
  intro nz
  obtain ⟨v,u⟩ := firstOne H nz
  simp [spool,u]
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
theorem frontAt (facts : Facts M) (c j B k H i : M.N) : Prefix R c j B k H i := by
  have t := transfer facts R (P:=fun A z =>
      let x := A.left z
      let y := A.right z
      Prefix A (A.left x) (A.left (A.right x)) (A.right (A.right x))
        (A.left (A.left y)) (A.right (A.left y)) (A.right y))
    (by unfold Prefix entry; dsimp only; track_pr) (by
      intro z
      unfold Prefix cutRoot raw two entry
      dsimp only
      rw [U.pair_unpair]
      action_std
      rw [some_iff,unpair (α:=ℕ) (β:=Expr),ofNat_nat,expr_nil]
      exact frontNat _ _ _ _ _ _)
    (R.pair (R.pair c (R.pair j B)) (R.pair (R.pair k H) i))
  simp only [R.left_pair,R.right_pair] at t
  exact t
end
end R5TRLastWord
