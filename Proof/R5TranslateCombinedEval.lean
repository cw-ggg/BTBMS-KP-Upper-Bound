import R5TranslateCombinedEvalRows

/-! 制表燃料的实例。输入仅为剩余低型行的查询及独立的普通种子界。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateCombined.Eval
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open R5AdmissibleModel
open R5TranslatePool (entries)
open R5TranslateProgram (DiagramFor I)
open R5TranslateRows (Axioms ValidAt)
open R5UpperKB.Machine (implementation)
open R5UpperChecker (checker proofs)
open R5AdmissibleDomain (PerSeed)
open R5TranslateEval (P)
open scoped Classical
noncomputable section

variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
    {F : R5UpperTruth.Frame L} {G : L.M} {K : F.Context G}
    {h d i b n : N L} {r T S q g : Obj V} {flag : Bool} {W : DiagramFor K R (entries L r) h d}
    {σ : Env L}

theorem spec : R5TranslateFixed.Spec R P := R5TranslateFixed.of_all R P (R5TranslateEval.faithful R)

theorem laws : RawLaws R P := fun p => R5TranslateEval.laws R p

theorem checked_head (h : N L) : Accepted L checked h ↔ R5TranslateEnd.Strict R h ∧
    R5TranslateExpand.Selected R h ∧ R5TranslateVerified.Tests R h ∧ R5TranslateLogic.Tests R h ∧
    R5TranslateSorts.Tests R h ∧ R5TranslateLow.Tests R h := checks R h

theorem comparison : E L (indexOf (implementation checked).index) = Machine.Cmp R checked ∧
    ∀ x y, (implementation checked).index.eval (Nat.pair x y) =
      Part.some (if R5AdmissibleRoot.earlier checker x y then 1 else 0) :=
  ⟨Machine.same checked R,(implementation checked).computes⟩

variable {R}

theorem number (a : Setup K R P h b r flag d W T S q)
    (m : i<R.S (top R h)) (v : R5TranslateVerified.Number R (slot R h i))
    (u : I K W (stmt R h i) n.val σ g) :
    R5TranslateNumber.Certificate K W P (slot R h i) ∧
    R5AdmissibleSemantics.TrueLine (inL V) F.c F.d F.t K.v n.val g :=
  ⟨a.certificate (laws R) m v,a.number (laws R) m v u⟩

theorem axioms (a : Setup K R P h b r flag d W T S q) (u : Requests K W) :
    Axioms R h (Limit K R h) (I K W) (fun m g => K.Leaf m g ∨ Images K W m g) ∧
    ValidAt K (Images K W) := a.axioms (laws R) u

theorem concrete (R : RawModel (E L)) (F : R5UpperTruth.Frame L) (ok : Accepted L checked h)
    (extra : N L) : ∃ G : L.M, R5TranslateImp.Edges checked h G ∧ (∀ x y : N L,
      Graph.Entry (inL V) G.val x.val y.val ↔ ∃ t, Machine.Cert R checked h x y t) ∧
    ∀ J : F.Context G, ∃ K : F.Context G, Sub (inL V) J.v K.v ∧
      K.l=J.l ∧ K.r=J.r ∧ K.R=J.R ∧ (∀ i, i<8 → K.σ i=J.σ i) ∧ ∃ b r, extra<b ∧
      ∃ flag d, ∃ Q : DiagramFor K R (entries L r) h d, ∃ T S q, Setup K R P h b r flag d Q T S q :=
  actual R P (spec R) F ok extra

def Queries (C : Machine.Parts checker) := ∀ {X : Type} [Nonempty X] {Y : Relation X} {M : Layer Y}
    [LinearOrder (N M)] [_root_.Zero (N M)] {s : RawModel (E M)}
    {H : R5UpperTruth.Frame M} {A : M.M} {J : H.Context A} {j z : N M} {a : Obj Y}
    {t : Bool} {k : N M} {Q : DiagramFor J s (entries M a) j k} {T S q : Obj Y},
    Setup J s C j z a t k Q T S q → Requests J Q

abbrev Residual := Queries P

theorem heads_for (C : Machine.Parts checker) (sp : R5TranslateFixed.Uniform C)
    (law : ∀ {X : Type} [Nonempty X] {Y : Relation X} {M : Layer Y}
      [LinearOrder (N M)] [_root_.Zero (N M)] (s : RawModel (E M)), RawLaws s C)
    (u : Queries C) : HeadSound (withFuel C) := by
  intro X _ Y M _ j ok
  obtain ⟨ord,z,⟨s⟩⟩ := model M
  obtain ⟨H⟩ := R5UpperTruth.frame M
  obtain ⟨A,e,_,t⟩ := actual s C (sp s) H ok s.zero
  obtain ⟨J⟩ := H.context A
  obtain ⟨K,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a⟩ := t J
  rintro ⟨_,m,path⟩
  exact a.reject (law s) (u a) (K.trace_of_path m path (fun x y => (e x y).mpr))

theorem heads (u : Residual) : HeadSound checked := heads_for P (fun s => spec s) (fun s => laws s) u

theorem internal (u : Residual) : R5AdmissibleRoot.Internal (implementation checked) :=
  R5UpperKB.internal _ (heads u)

theorem theory (u : Residual) : R5AdmissibleDomain.sizeS < Bare.pto Syntax.D₁Named :=
  R5AdmissibleRoot.theory_strict _ proofs (internal u)

theorem chain (u : Residual) (p : PerSeed) :
    let s := proofs.sound R5AdmissibleDomain.standard_valid
    let root := R5AdmissibleRoot.position s []
    let order := R5AdmissibleRoot.declared (implementation checked) s
    R5AdmissibleDomain.B p.globalWO ≤ R5AdmissibleDomain.sizeS ∧ R5AdmissibleDomain.sizeS ≤ root ∧
    root < order.otp ∧ order.otp ≤ Bare.pto Syntax.D₁Named ∧ order.otp = root + 1 ∧
    Bare.proves Syntax.D₁Named order := R5AdmissibleRoot.chain _ proofs (internal u) p

theorem upper (u : Residual) (p : PerSeed) :
    R5AdmissibleDomain.B p.globalWO < Bare.pto R5UpperEnumeration.UNamed :=
  (p.bound.trans_lt (theory u)).trans_le R5UpperEnumeration.monotone

end
end R5TranslateCombined.Eval
