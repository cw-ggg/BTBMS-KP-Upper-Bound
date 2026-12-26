import R5TranslateCombinedJoined
import R5TranslateLowActual
import R5TranslateRepresent

/-! 实际同图的三支余项全部消去。普通域与该理论的比较仍由逐种子界提供。 -/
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
open R5TranslateEval (P)
open R5AdmissibleDomain (PerSeed)
open R5UpperKB.Machine (implementation)
open R5UpperChecker (proofs)
variable {h d i : N L} {r T S t : Obj V} {flag : Bool} {W : DiagramFor K R (entries L r) h d}

theorem Setup.transfers (a : Setup K R P h b r flag d W T S t) : R5ClockQuery.Transfers K W :=
  fun _ _ _ tr row => R5TranslateRepresent.actual a tr row

theorem Setup.direct (a : Setup K R P h b r flag d W T S t) : Direct K W :=
  a.joined a.transfers (fun _ pos c => clock_atoms a.placed a.agreed pos c)

theorem Setup.true_line (a : Setup K R P h b r flag d W T S t) (v : Site K W i n σ g) :
    TrueLine (inL V) F.c F.d F.t K.v n.val g :=
  (a.dispatch (laws R) v).elim id (a.direct i n σ g)

theorem finish : Finish := fun a => a.direct

theorem checked_sound : HeadSound checked := heads_direct finish

theorem checked_internal : R5AdmissibleRoot.Internal (implementation checked) := internal_direct finish

theorem size_strict : R5AdmissibleDomain.sizeS < Bare.pto R5AdmissibleModel.Syntax.D₁Named :=
  theory_direct finish

/-- 根的后继给出严格间隔，此处还没有用到普通种子。 -/
theorem checked_root :
    let s := proofs.sound R5AdmissibleDomain.standard_valid
    let root := R5AdmissibleRoot.position s []
    let order := R5AdmissibleRoot.declared (implementation checked) s
    R5AdmissibleDomain.sizeS ≤ root ∧ root < order.otp ∧ order.otp ≤ Bare.pto Syntax.D₁Named ∧
    order.otp = root + 1 ∧ Bare.proves Syntax.D₁Named order := by
  have u := R5AdmissibleRoot.proved _ proofs checked_internal
  exact ⟨R5AdmissibleRoot.size_root proofs R5AdmissibleDomain.low R5AdmissibleDomain.standard_valid,
    R5AdmissibleRoot.root_strict _ _,Bare.otp_le u,R5AdmissibleRoot.root_last _ _,u⟩

theorem checked_chain (p : PerSeed) :
    let s := proofs.sound R5AdmissibleDomain.standard_valid
    let root := R5AdmissibleRoot.position s []
    let order := R5AdmissibleRoot.declared (implementation checked) s
    R5AdmissibleDomain.B p.globalWO ≤ R5AdmissibleDomain.sizeS ∧ R5AdmissibleDomain.sizeS ≤ root ∧
    root < order.otp ∧ order.otp ≤ Bare.pto Syntax.D₁Named ∧ order.otp = root + 1 ∧
    Bare.proves Syntax.D₁Named order := R5AdmissibleRoot.chain _ proofs checked_internal p

theorem upper_checked (p : PerSeed) :
    R5AdmissibleDomain.B p.globalWO < Bare.pto R5UpperEnumeration.UNamed := upper_direct finish p
end
end R5TranslateCombined.Eval
