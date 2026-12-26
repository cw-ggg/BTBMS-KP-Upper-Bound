import R5TRClosedRows
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosed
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
open R5TRTerminal (forests closed Body Children)
open R5TRReadback (Letters)

def outer (facts : Facts M) : Body G (forests f) (closed f (closedCmp f)) where
  children := children f facts
  blocks := {
    graph := rows f
    total := by
      rintro _ ⟨s,rfl⟩
      obtain ⟨v,h⟩ := rowExists f s
      exact ⟨v,padded f facts h,(rowAt f _ _).mpr h⟩
    strict := by
      rintro _ _ _ _ _ _ ⟨s,t,rfl,rfl,l⟩ _ _ a b
      exact strict f facts ((rowAt f _ _).mp a) ((rowAt f _ _).mp b) l }

theorem badClosed (facts : Facts M) (w : HasW G) : Bad G (pool f) :=
  (outer f facts).bad w (R5TRTerminal.forestLow f) (R5TRTerminal.closedLow f _) (R5TRTerminal.pathBad f)

end
end R5TRClosed
