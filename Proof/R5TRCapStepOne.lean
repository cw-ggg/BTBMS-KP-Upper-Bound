import R5TRCapStep
import R5TRCapSlice
import R5TRCapSupport
import R5TRPriceFamily
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRCapStep
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRPrice R5TRPhysicalCover
open scoped R5WCode
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {W : Window G} {F H : M.F} {q tok : M.R} {w : HasW G} (facts : Facts M)
local notation "P₀" => price f W F w
local notation "D₀" => frozen W f facts
local notation "C₀" => R5TRLastWord.C f W facts
local notation "L₀" => R5TRLastWord.L f W facts

theorem project : Project W f facts := by
  intro k x y b s r a
  apply (R5TRCapSupport.projectAt_iff facts).mpr
  intro sc _ n Y above _
  obtain ⟨z,fit,st⟩ := sc.steps facts
  exact ⟨z,fit,st n,R5TRCapSlice.slice facts sc above⟩

theorem realCaps (c : Chart G (axis W) (Update f) F) : Caps W F f facts q tok :=
  R5TRPhysicalCover.caps facts c (project facts)

theorem oneOfFinal (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C₀ P₀) H)
    (sel : ∀ i, M.upper (Rows.mother G (G.col q i)) (mothers W H)) :
    One W F f L₀ H P₀ (G.pair q tok) :=
  R5TRPrice.oneOfFinal facts c h sel (realCaps facts c)

theorem oneOfGrade (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C₀ P₀) H)
    {n : ℕ} {S : M.F} (sub : ∀ p, M.upper p S → M.upper p (mothers W H))
    (req : Presentation ((D₀).rows f n S) q) :
    One W F f L₀ H P₀ (G.pair q tok) :=
  R5TRPrice.oneOfGrade facts c h sub req (realCaps facts c)
end
end R5TRCapStep
