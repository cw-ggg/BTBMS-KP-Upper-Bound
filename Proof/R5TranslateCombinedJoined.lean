import R5TranslateCombinedActual
import R5CAInputs
import R5ClockQueryRun
import R5TranslateLowTerminal

/-! 同一张受检译图上，用一条内外表读值定理供给概括和时钟。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5TranslateCombined.Eval
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics R5TranslateLow
open R5TranslateRows (Decoder succ)
open R5TranslateVerified (dep Con Rel ga)
open R5TranslatePool (Diagram AtomRule)
open R5UpperTruth (memAt_iff)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {F : R5UpperTruth.Frame L} {G : L.M} {K : F.Context G}
    {A : AtomRule (inL V)} {Q : Diagram R A} {Y : Obj V}
    {p q e b n : N L} {f g v : Obj V} {σ : Env L}
open R5TranslatePool (entries)
open R5TranslateProgram (DiagramFor)
open R5TranslateRec (matrixCode)
open R5TranslateEval (P)
open R5AdmissibleDomain (PerSeed)
open R5ClockQuery (Transfers)
variable {h d i : N L} {r T S t : Obj V} {flag : Bool} {W : DiagramFor K R (entries L r) h d}

/-- 只在真实的前提为真时定出时钟。矩阵左图像在递归之前一次选定。 -/
theorem Setup.run_at (a : Setup K R P h b r flag d W T S t) (tr : Transfers K W)
    (r : ClockAtoms K W) (c : Clock R e p) : RunAt K W e n σ := by
  intro _ _ v sub ty _ root _ preR ok I slot _ img
  obtain ⟨D,tags,_,_⟩ := R5CA.inputs a
  obtain ⟨E,clock,fixed⟩ := clock_fixed D tags r sub root preR ok (I:=I) slot
  exact ⟨E,fixed,R5ClockQuery.run tr a.rules.2.2.2 c root.row sub clock ty img⟩

theorem Setup.joined (a : Setup K R P h b r flag d W T S t) (tr : Transfers K W)
    (atoms : ∀ i, i < R.S (top R h) → Clock R (matrixCode R (slot R h i)) (stmt R h i) →
      ClockAtoms K W) : Direct K W := by
  apply (R5CA.direct_iff a (fun Z => tr Z.trans Z.row)).mpr
  intro i n σ g v _ c
  exact clock_run a.placed.view.decode (R5TranslateLow.tags a.agreed _ W) c v.image.2
    (a.run_at tr (atoms i v.pos c) c)
end
end R5TranslateCombined.Eval
