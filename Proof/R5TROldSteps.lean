import R5TRCapStepTransfer
set_option autoImplicit false
namespace R5TROldSteps
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRReadback R5TRPropagate R5TRBooks R5TRPhysicalCover
open R5TRLastWord (block)
open scoped R5WCode
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  (facts : Facts M) {s r a : M.N} {x y : M.R}
local notation "pos₁" => R5TRBooks.pos f (event G G.zero false)
local notation "state" => f.p.stateAt s
local notation "X₀" => block f s r (col f x) (pos₁ x)
local notation "Y₀" => block f s a (col f y) (pos₁ y)
local notation "dist" => sub R (program pr_number R r) (program pr_number R a)

include facts in
/-- The first cut consumes one key of the child. The mother's cursor can still be zero.
The physical inclusion suffices, independently of the two log lengths. -/
theorem steps
    (src : program pr_column R (R.pair state r) = R.S (col f x))
    (dst : program pr_column R (R.pair state a) = R.S (col f y))
    (limitAt : R.S R.zero ≤ limit R (col f x))
    (inside : ∃ h p H, pos₁ y ≤ h ∧ f.At s a h p H ∧ InHeight R (R.pair a h) r) :
    ∃ z, Fits R X₀ Y₀ z ∧ ∀ n,
      Steps R (capped R state r (R.S R.zero) a) a (pos₁ y) dist (program pr_size R z) Y₀ n := by
  obtain ⟨h,_,_,le,_,inc⟩ := inside
  have cursor (v : M.R) : pos₁ v = min (R.S R.zero) (limit R (col f v)) := by
    rw [finitePos,Ground.zero,f.p.zero]; rfl
  have pos : R.zero < R.S R.zero := by
    rw [R.s]; exact R.M.lt_next _
  rw [cursor x,min_eq_left limitAt]
  exact R5TRCapStep.steps facts (f.p.valid s) src dst inc pos limitAt le (cursor y) _ _
end
end R5TROldSteps
