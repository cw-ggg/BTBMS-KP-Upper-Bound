import R5TranslateCombinedLow

/-! 从同一个原头和单张实际图，排除该图中的内部下降列。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5TranslateCombined
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open R5AdmissibleModel
open R5TranslatePool (entries)
open R5TranslateProgram (DiagramFor)
open R5UpperKB.Machine (implementation)
open R5UpperChecker (proofs)
open R5AdmissibleDomain (PerSeed)
noncomputable section

def Residual := ∀ {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
    {F : R5UpperTruth.Frame L} {G : L.M} (K : F.Context G) (h b : N L) (r : Obj V)
    (flag : Bool) (d : N L) (W : DiagramFor K R (entries L r) h d) (T S q f : Obj V),
    Setup K R h b r flag d W T S q f → Requests K W

theorem heads (u : Residual) : HeadSound program := by
  intro X _ Y M _ j accepted
  obtain ⟨ord,z,⟨R⟩⟩ := model M
  obtain ⟨F⟩ := R5UpperTruth.frame M
  obtain ⟨G,e,_,t⟩ := actual R F accepted R.zero
  obtain ⟨J⟩ := F.context G
  obtain ⟨K,_,_,_,_,_,b,r,_,flag,d,W,T,S,q,f,a⟩ := t J
  rintro ⟨_,m,path⟩
  apply a.reject (u R K j b r flag d W T S q f a)
  exact K.trace_of_path m path (fun x y => (e x y).mpr)

theorem internal (u : Residual) : R5AdmissibleRoot.Internal (implementation program) :=
  R5UpperKB.internal _ (heads u)

theorem theory (u : Residual) : R5AdmissibleDomain.sizeS < Bare.pto Syntax.D₁Named :=
  R5AdmissibleRoot.theory_strict _ proofs (internal u)

theorem chain (u : Residual) (p : PerSeed) :
    let s := proofs.sound R5AdmissibleDomain.standard_valid
    let root := R5AdmissibleRoot.position s []
    let order := R5AdmissibleRoot.declared (implementation program) s
    R5AdmissibleDomain.B p.globalWO ≤ R5AdmissibleDomain.sizeS ∧ R5AdmissibleDomain.sizeS ≤ root ∧
    root < order.otp ∧ order.otp ≤ Bare.pto Syntax.D₁Named ∧ order.otp = root + 1 ∧
    Bare.proves Syntax.D₁Named order := R5AdmissibleRoot.chain _ proofs (internal u) p

theorem upper (u : Residual) (p : PerSeed) :
    R5AdmissibleDomain.B p.globalWO < Bare.pto R5UpperEnumeration.UNamed :=
  (p.bound.trans_lt (theory u)).trans_le R5UpperEnumeration.monotone

end
end R5TranslateCombined
