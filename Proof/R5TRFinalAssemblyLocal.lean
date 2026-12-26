import R5TRFinalAssembly
import R5TRClosedSelectTest
import R5TRSiblingBound
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
namespace R5TRFinalAssembly
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRAssembly
open R5TRNeighbors R5TRJoined R5TRHigher
open R5TRCursor (program)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {q tok : M.R} {n : ℕ} {S : M.F}
  {s : Stage G} {u : Program.State a s}
open Request (allSlots)
open R5TRTerminal (Body)
open R5TRClosedSelect (Test rowChosen choice)
open R5TRSiblingBound (Separates Mixed)

/-- 可由终表上的两项分隔条件送回原接口，代理图无需作为独立输入。 -/
theorem ofSeparates (hm : 2 ≤ m) (d : Actual a) (tr : (program a).Trace (m-1) s u)
    (ch : Chosen G a.P u.r.mothers q) (sign : G.edge (tokens a.W a.F) (allSlots G q) tok)
    (body : Mixed u.r q) (sep : Separates u.r q tok) : BodyAt u.r q tok :=
  (bodies_iff d ch sign).mpr (R5TRSiblingBound.bodies hm d tr ch sign body sep)

variable (f) (facts) (w : HasW G) (sch : RealClock.Scheme G)
local notation "T₀" => Start.actual f facts w sch
local notation "free₀" => free G (G.numeral G.zero)

/-- 在筛后所选列上，用原自由首池检验每一项的廉价替换。 -/
def FreeTest := Test G (T₀).P (row T₀ free₀) (choice f facts w sch).choose

theorem ofFreeTest (test : FreeTest f facts w sch) : Ordinary T₀ := by
  have orig := (rowChosen f facts w sch).choose_spec.1
  have seed := (choice f facts w sch).choose_spec.1
  exact ofInitial orig ((R5TRClosedSelect.preservation orig seed).mpr test)

theorem ofLocal (hm : 2 ≤ m) (test : FreeTest f facts w sch)
    (body : ∀ s (u : Program.State T₀ s), (program T₀).Trace (m-1) s u →
      ∀ q, Chosen G (T₀).P u.r.mothers q → ∀ tok, G.edge (tokens (T₀).W (T₀).F) (allSlots G q) tok →
        Nonempty (Mixed u.r q) ∧ Separates u.r q tok) : LocalInputs T₀ := by
  refine ⟨ofFreeTest f facts w sch test,?_⟩
  intro s u tr q ch tok sign
  obtain ⟨⟨mixed⟩,sep⟩ := body s u tr q ch tok sign
  exact ofSeparates hm (actual f facts w sch) tr ch sign mixed sep
end
end R5TRFinalAssembly
