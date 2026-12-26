import R5TRCapStepTransfer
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
open R5TRLastWord (Reads block onSource)
variable {s r a i j k : M.N} {x y e g u v b : M.R}
local notation "time" => event G (R.S k) false
local notation "pos₁" => R5TRBooks.pos f time
local notation "dist" => sub R (program pr_number R r) (program pr_number R a)

local notation "X₀" => block f s r (col f x) (pos₁ x)
local notation "Y₀" => block f s a (col f y) (pos₁ y)
local notation "state" => f.p.stateAt s
local notation "N" => R.S (R.S k)
local notation "cap₀" => capped R state r N a

/-- One physical position serves every actual capped phase, including
nonstandard bounds, independently of the chosen strict cover. -/
theorem Scene.steps (sc : Scene W f facts k x y b s r a) :
    ∃ z, Fits R X₀ Y₀ z ∧ ∀ n, Steps R cap₀ a (pos₁ y) dist (program pr_size R z) Y₀ n := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,lx,ly,pre,rfl,rfl,_,_,_,_,lt,cut,_,_,_,_,_,_,_,
    ⟨_,_,_,le,_,_,inside⟩,_⟩ := sc
  have src := ly.2.2
  rw [pre.1 _ le_rfl] at src
  have pos : R.zero < N := by
    rw [R.z,congrFun R.s (R.S k)]
    exact (R.M.zero _).trans_lt (R.M.lt_next _)
  have bound : N ≤ limit R (col f x) := by
    rw [congrFun R.s (R.S k)]
    exact (R.M.next _ _).mpr lt
  rw [cut]
  exact R5TRCapStep.steps facts (f.p.valid _) lx.2.2 src inside pos bound le
    (finitePos f (R.S k) false y) _ _
end
end R5TRPhysicalCover
