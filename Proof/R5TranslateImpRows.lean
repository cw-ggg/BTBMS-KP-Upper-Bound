import R5TranslateImpFuel
import R5TranslateRows

/-! 在同一上下文消费行组的接线。额外叶只允许已造出的 (元数, 公式) 对。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5TranslateImp
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics R5UpperKB R5UpperTranslation R5TranslateEnd
open R5TranslateRows (Inputs ValidAt one_value local_leaf)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
  {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
  [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
  {q f pool T : Obj V} {h d : N L} {b : Bool} {I : Image L}
  {c : R5AdmissibleRoot.Checker} (P : Machine.Parts c)
  {extra : Obj V → Obj V → Prop}

theorem bridge_D (edges : Edges D h G) (graphs : Graphs J (dict d (R.right (R.right h))))
    (cp : Copy R J h pool T I (Atom J) b d q) (e : J.End f) :
    R5TranslateRows.Local J (size R J).val q f := by
  obtain ⟨z,_,_,mw,ap,iff'⟩ := witness J R edges graphs cp e
  exact one_value cp.well z.property mw ap iff'.mp

theorem bridge (edges : Edges P h G)
    (graphs : Graphs J (tests (R5TruthArithmetic.fuel P) d (R.right (R.right h))))
    (cp : Copy R J h pool T I (Atom J) b d q) (e : J.End f) :
    R5TranslateRows.Local J (size R J).val q f := by
  obtain ⟨wf,z,_,_,mw,ap,iff'⟩ := witness_for R J P edges graphs cp.domain cp.tree e
  exact one_value wf z.property mw ap iff'.mp

theorem leaf (edges : Edges P h G)
    (graphs : Graphs J (tests (R5TruthArithmetic.fuel P) d (R.right (R.right h))))
    (cp : Copy R J h pool T I (Atom J) b d q) (e : J.End f) (wf : Well (inL V) f J.n) :
    ∀ g t, Gen (inL V) J.n g (size R J).val q → Imp (inL V) J.n t g f →
      TrueLine (inL V) F.c F.d F.t J.v J.n t :=
  fun _ _ => local_leaf cp.well wf (bridge J R P edges graphs cp e)

theorem reject (ok : Check R h) (edges : Edges P h G)
    (graphs : Graphs J (tests (R5TruthArithmetic.fuel P) d (R.right (R.right h))))
    (cp : Copy R J h pool T I (Atom J) b d q)
    (rows : Inputs J R h extra pool T I (initial J) q) (valid : ValidAt J extra)
    (e : J.End f) (wf : Well (inL V) f J.n) :
    ¬∃ X, Mem (inL V) X F.B.D.val ∧ J.Describes X :=
  R5TranslateRows.reject ok rows valid e wf (bridge J R P edges graphs cp e)

end
end R5TranslateImp
