import R5TRPhysicalCoverEnd
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3200
namespace R5TRPhysicalCover
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRNest
open scoped R5WCode
noncomputable section
variable {M : Model} {G : Ground M} {W : Window G} {F : M.F}
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {f : Frame path R} (facts : Facts M)
open R5TRSplit (raw addLt)
variable {E Y V T : M.N}

/-- The old block may have a following body in the ambient expression.
On the expanded side only closing tokens may follow the root. -/
def Slice (R : RawModel M.pred) (E Y V T : M.N) :=
  ∃ l, (∀ i, i < l → raw R E i = raw R Y i) ∧
    (∀ i, raw R V (R.S i) ≠ R.zero → raw R E (add R l i) = raw R V (R.S i)) ∧
    ∀ i, raw R Y (add R l i) = raw R T (R.S i)

include facts in
theorem cancel (lt : Before R E Y) (sl : Slice R E Y V T)
    (head : raw R V R.zero = raw R T R.zero) : Before R V T := by
  obtain ⟨l,common,left,right⟩ := sl
  obtain ⟨t,pre,diff⟩ := R5TRNeighbors.discrepancy facts lt
  obtain ⟨i,rfl⟩ := R5TRPrice.decompose (R:=R) facts (show l ≤ t from
    le_of_not_gt (fun w => diff.ne (common _ w)))
  have weak (j) : raw R V (R.S j) ≤ raw R E (add R l j) := by
    by_cases z : raw R V (R.S j) = R.zero
    · rw [z,R.z]; exact R.M.zero _
    exact (left j z).ge
  have strict := ((weak i).trans_lt diff).trans_eq (right i)
  rcases (R5TRRegistration.laws R facts V T V).2.2 with h|rfl|h
  · exact h
  · exact (lt_irrefl _ strict).elim
  obtain ⟨m,same,rev⟩ := R5TRNeighbors.discrepancy facts h
  rcases R5TRTrack.view R m with rfl|⟨j,rfl⟩
  · exact (rev.ne head.symm).elim
  rcases lt_trichotomy j i with p|rfl|p
  · rw [←right,←pre _ (addLt facts _ p)] at rev
    exact (rev.not_ge (weak j)).elim
  · exact (strict.not_ge rev.le).elim
  rw [R.s] at same
  rw [R.s] at strict
  exact (strict.ne (same _ ((R.M.next _ _).mpr p |>.trans_lt (R.M.lt_next _))).symm).elim
end
end R5TRPhysicalCover
