import R5TRNeighborsLex
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TRNeighbors
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open R5TRSplit
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window)
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) {D : Frozen G}
  {W : Window G} {F : M.F} {p q x y : M.R} {n : ℕ} {i a H b J j l r k s t d z : M.N}


theorem rawBreak (A B : List ℕ) (h : EncLt A B) :
    ∃ i, A.take i = B.take i ∧ A[i]?.getD 0 < B[i]?.getD 0 := by
  obtain ⟨u,x,y,s,t,a,b,v⟩ := h [] []
  have read (C : List ℕ) (n : ℕ) (w : List ℕ) (e : C ++ [0] = u ++ n :: w) :
      C.take u.length = u ∧ C[u.length]?.getD 0 = n := by
    have l := congrArg List.length e
    simp only [List.length_append,List.length_nil,List.length_cons] at l
    have lt : u.length ≤ C.length := by omega
    constructor
    · rw [←List.take_append_of_le_length (l₂:=[0]) lt,e,List.take_left]
    have g : (C ++ [0])[u.length]? = some n := by
      rw [e,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
    rcases lt.eq_or_lt with k|k
    · rw [k,List.getElem?_concat_length] at g
      rw [k,←Option.some.inj g,List.getElem?_eq_none le_rfl]; rfl
    rw [List.getElem?_append_left k] at g
    rw [g]; rfl
  exact ⟨u.length,(read _ _ _ a).1.trans (read _ _ _ b).1.symm,by
    rw [(read _ _ _ a).2,(read _ _ _ b).2]; exact v⟩

theorem pr_take : Primrec (fun z : ℕ × ℕ => (tapes z.1).1.take z.2) :=
  Primrec.list_take.comp snd (pr_forest.comp fst)

theorem discrepancy (facts : Facts M) (lt : Before R H J) :
    ∃ i, (∀ j, j < i → raw R H j = raw R J j) ∧ raw R H i < raw R J i := by
  have t := transferEx facts R (P:=fun B z =>
      let a := B.left (B.left z)
      let b := B.right (B.left z)
      let i := B.right z
      Before B a b → program pr_take B (B.pair a i) = program pr_take B (B.pair b i) ∧
        raw B a i < raw B b i) (by dsimp only; unfold Before; track_pr) (by
    intro z
    unfold Before raw
    action_std
    simp only [lPair,rPair,encode_injective.eq_iff]
    by_cases e : ExprLt (ofNat Expr (U.left z)) (ofNat Expr (U.right z))
    · have d := columns _ _ (forest _) e
      rw [encode_ofNat,encode_ofNat] at d
      obtain ⟨i,a⟩ := rawBreak _ _ d
      exact ⟨i,fun _ => a⟩
    exact ⟨0,fun h => (e h).elim⟩) (R.pair H J)
  obtain ⟨i,h⟩ := t
  simp only [R.left_pair,R.right_pair] at h
  refine ⟨i,?_,(h lt).2⟩
  intro j l
  have g := transfer facts R (P:=fun B z =>
      let a := B.left (B.left z)
      let b := B.right (B.left z)
      let i := B.left (B.right z)
      let j := B.right (B.right z)
      program pr_take B (B.pair a i) = program pr_take B (B.pair b i) → j < i →
        raw B a j = raw B b j) (by dsimp only; track_pr) (by
    intro z
    unfold raw
    action_std
    rw [encode_injective.eq_iff]
    intro eq u
    rw [←List.getElem?_take_of_lt u,eq,List.getElem?_take_of_lt u]) (R.pair (R.pair H J) (R.pair i j))
  simp only [R.left_pair,R.right_pair] at g
  exact g (h lt).1 l
end
end R5TRNeighbors
