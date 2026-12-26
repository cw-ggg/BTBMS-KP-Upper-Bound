import R5TRNeighborsEarlier
import R5TRLastWordOrder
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

variable {f} {A tag : M.R} {L U : M.N}
open R5TRPrice (cost costAt history dropAt)
variable {tok u v γ : M.R}
open R5TRPropagate (event)
open R5TRBooks (Lex Terminal compareAt lexTrans)
variable {B P : Axis M} {S T₀ : M.F}
local notation "start₀" => event G G.zero false
local notation "cmp₀" => R5TRBooks.compare W f T₀
local notation "row₁" => firstPool W F f cmp₀ S
theorem sameFirst (w : HasW G) (H : M.F) :
    row₁ γ = firstPool W F f cmp₀ H γ := by
  refine axisEq ?_ (fun _ _ => Iff.rfl)
  intro z
  change R5TRBooks.BeforeCut _ _ _ _ _ _ ∧ _ ↔ R5TRBooks.BeforeCut _ _ _ _ _ _ ∧ _
  rw [R5TRBooks.firstBefore w,R5TRBooks.firstBefore w]


/-- A selection on the original first cut suffices in the bad case.
Tag uniqueness locates the winner in this very row. -/
theorem belowSelected (facts : Facts M) (chart : Chart G (axis W) (Update f) F)
    (w : HasW G) (c : Chart G (R5TRBooks.cells W)
      (R5TRBooks.Rule W F f cmp₀ (R5TRPrice.price f W F w)) S)
    (picked : Bad G (row₁ γ) → ∃ z, SameColumn G y z ∧ (row₁ γ).has z ∧
      G.edge (R5TRBooks.selected W S) start₀ z ∧
      Lex W f T₀ (x,R5TRBooks.pos f start₀ x) (z,R5TRBooks.pos f start₀ z)) :
    Below G (R5TRPrice.price f W F w) (row₁ γ) x y := by
  intro v chosen
  obtain ⟨z,site,h,sel,less⟩ := picked ⟨v,chosen.1⟩
  obtain ⟨d,m,t⟩ := (R5TRBooks.selectedAt W S _ _).mp sel
  obtain ⟨_,u,k,i,rfl⟩ := (R5TRBooks.read c (R5TRPropagate.here G _ _) m z).mp t
  have g := k.1.1 i
  obtain rfl := R5TRBooks.unique facts (R5TRBooks.memHead W F f chart g.1.1 g.2)
    (R5TRBooks.memHead W F f chart h.1.1 h.2)
  have unique := chooseBad G _ _ (R5TRPrice.paid f W F w) (poolDefined w S cmp₀ _)
    (fun _ a => a.1.1) ⟨v,chosen.1⟩
  obtain rfl := unique.unique k chosen
  exact ⟨i,site,(compareAt W f T₀ _ _ _ _).mpr less⟩
end
end R5TRNeighbors
