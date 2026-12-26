import R5TRClosedKeysChildren
import R5TRClosedList
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosedKeys
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRAlignment.Frame R5TRRegistration R5TRClock
open R5TRSplit (startAt total part)
open R5TRLastWord (trunk)
open R5UpperKernel (weakIndex weak_test)
open R4Validity (enc)
open TBMS.Native (Expr ExprLt)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {X : Type} {Γ : Ctx M X}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {m : ℕ} {path : R5TRClock.Path m G}
  (f : Frame path R)
open R5TRClosed (pr_norm physicalAddr record firstPool pool)
open R5TRSplit (owner root body piece count raw)
open R5TRAssembly (Start)
open R5TRTerminal (Body selected)
open R5TRClosed (shortChosen)
variable (facts : Facts M) (w : HasW G) (sch : RealClock.Scheme G)
local notation "T" => Start.actual f facts w sch

/-- The same closed comparison and original signs as in Span.End.inner. -/
def inner : ∀ q, Chosen G (T).W.signs (pool f) q → Body G (selected G (pool f) q) (firstPool T) :=
  R5TRClosedList.inner T (children f facts w sch) (keys f (shortChosen T).choose facts)

def start : R5TRTerminal.Start f (firstPool T) :=
  R5TRClosedList.start T (children f facts w sch) (keys f (shortChosen T).choose facts)

theorem badFirst : Bad G (firstPool T) :=
  R5TRClosedList.badFirst T (children f facts w sch) (keys f (shortChosen T).choose facts)
end
end R5TRClosedKeys
