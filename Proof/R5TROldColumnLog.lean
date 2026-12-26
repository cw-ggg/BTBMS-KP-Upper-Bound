import R5TROldColumnPrefix
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TROldColumn
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRFibres R5TRNeighbors
open R5TRPropagate (Window event Register)
open R5TRBooks (Picked InUnion Rule cells names namesPaid read domainAt memHead writtenTag)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {W : Window G} {F C S : M.F} {P : Axis M} {x y A tag : M.R} {s L U i : M.N}
open R5TRSplit
open OneY.PairPTO OneY.PairPTO.Calibration Encodable Denumerable R5WCode
open GapStudy.ThreeSort.Arithmetic
variable {a b c K D : M.N} {B : M.R}

theorem noStep (facts : Facts M) (cl : Closed f s b) (st : Step f s a b) : False := by
  obtain ⟨_,e,h⟩ := cl
  obtain ⟨_,_,u,v,_⟩ := st
  obtain rfl := R.succ_injective (e.symm.trans u)
  have nil : program pr_first R R.zero = R.zero :=
    transfer facts R (P:=fun T _ => program pr_first T T.zero = T.zero)
      (by track_pr) (by intro _; action_std; rfl) R.zero
  rw [h,nil,R.z,R.s] at v
  exact ((R.M.zero _).trans_lt (R.M.lt_next _)).ne v

theorem stepDet (left : Step f s a b) (right : Step f s c b) : a = c := by
  obtain ⟨_,_,p,u,v⟩ := left
  obtain ⟨_,_,q,h,l⟩ := right
  obtain rfl := R.succ_injective (p.symm.trans q)
  have e := congrArg R.left (R.succ_injective (u.symm.trans h))
  rw [R.left_pair,R.left_pair] at e
  rw [R.succ_injective e] at v
  exact R.succ_injective (v.symm.trans l)

/-- A closed-start log is determined up to its last address, apart from
its names and unused entries. Both lengths can be internal numbers. -/
theorem samePath (facts : Facts M) (l : Log f s L U A) (r : Log f s K D B)
    (eq : R.M.atIndex U L = R.M.atIndex D K) :
    L = K ∧ ∀ i, i ≤ L → R.M.atIndex U i = R.M.atIndex D i := by
  let P (n : M.N) := n ≤ L → ∀ j, j ≤ K → R.M.atIndex U n = R.M.atIndex D j →
    n = j ∧ ∀ i, i ≤ n → R.M.atIndex U i = R.M.atIndex D i
  have low : Simple (numCtx M) P := by
    unfold P
    simp only [←not_lt,←R.less]
    have n := num (numId M)
    refine ((Local.Num.const L).lt n).neg.imp (allN ?_)
    intro _ _ _ p _ j
    have k := n.comp p
    refine ((Local.Num.const K).lt (num j)).neg.imp
      (((idxLow f (Local.Num.const U) k).eq (idxLow f (Local.Num.const D) (num j))).imp
        ((k.eq (num j)).and (allN ?_)))
    intro _ _ _ t _ i
    exact ((k.comp t).lt (num i)).neg.imp
      ((idxLow f (Local.Num.const U) (num i)).eq (idxLow f (Local.Num.const D) (num i)))
  refine G.induction low ?_ ?_ L le_rfl K le_rfl eq
  · intro _ j h x
    have z : G.zero = (0 : M.N) := f.p.zero.trans R.z
    rw [z] at x ⊢
    rcases R5TRTrack.view R j with e|⟨k,e⟩
    · rw [e,R.z] at x ⊢
      exact ⟨rfl,fun i hi => by rw [le_antisymm hi (R.M.zero _)]; exact x⟩
    rw [e,R.s] at x h
    exact (noStep facts (x ▸ l.1) (r.2 k ((R.M.next _ _).mp h)).1).elim
  intro n ih
  unfold P at ih ⊢
  rw [show G.succ n = R.M.S n by rw [Ground.succ,f.p.succ,R.s]]
  intro h j t u
  have lhs := (l.2 n ((R.M.next _ _).mp h)).1
  rcases R5TRTrack.view R j with e|⟨k,e⟩
  · rw [e,R.z] at u
    exact (noStep facts r.1 (u ▸ lhs)).elim
  rw [e,R.s] at u t ⊢
  have prev := stepDet (u ▸ lhs) (r.2 k ((R.M.next _ _).mp t)).1
  obtain ⟨rfl,w⟩ := ih ((R.M.next _ _).mp h).le k ((R.M.next _ _).mp t).le prev
  refine ⟨rfl,fun i hi => ?_⟩
  rcases hi.eq_or_lt with rfl|lt
  · exact u
  exact w _ (R.M.lt_next_iff.mp lt)
end
end R5TROldColumn
