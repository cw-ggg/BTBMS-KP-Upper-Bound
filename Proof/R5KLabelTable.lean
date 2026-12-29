import R5KLabelRead
import R5KDecodeGraph
import R5KReflectorCode

/-! 在原集合表上读取带编号以外的三个参数，再按合法性条件裁剪。 -/
set_option autoImplicit false
namespace R5KLabel
open OneY.PairPTO.ACA Second
open OmegaY.PTO.Gap Reduct Thin GapStudy.Separation BoundedDef
open R5KReflector R5KDecode
variable {U : Type} [Nonempty U] {V : ℕ → U → U → Prop} {E u : U} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] [LinearOrder (X V E)]
  {e : Num V ≃ X V E} (c : Book H E e) (R : RawModel (Eliminate.relation H))
  {k : Num V} (D : R5KVector.Stage V H.height k.val)
  (hi : Mem V u H.height) (h : Check.Succ V u E) (g : U)

include c hi h in
theorem Book.untrimmed : Reals V (R5KReflector.untrimmed R e (T D E g)) := by
  obtain ⟨l,t⟩ := c.graph
  obtain ⟨B⟩ := R5KVector.digits R.toRaw
  obtain ⟨r,b⟩ := keys R D c hi h
  let P := fun a d => ∃ i, Mem V i H.omega ∧ Graph.Entry V B.right a i ∧
    ∃ j, Mem V j H.omega ∧ Graph.Entry V B.left d j ∧
    ∃ n, Mem V n H.omega ∧ Graph.Entry V B.right d n ∧
    ∃ q, Mem V q D.keys ∧ Graph.Entry V r i q ∧
    ∃ x, Mem V x E ∧ Graph.Entry V l j x ∧
    ∃ y, Mem V y E ∧ Graph.Entry V l n y ∧ R5KPoints.Edge V D.d g q x y
  apply pull R D.C.kp P (by unfold P R5KPoints.Edge; kp_form)
  intro z
  unfold P
  rw [project B.snd,project B.fst,project B.snd]
  simp only [b,t]
  constructor
  · rintro ⟨q,_,v,_,_,rfl,_,_,rfl,w⟩
    exact ⟨q,v,w⟩
  rintro ⟨q,v,w⟩
  exact ⟨q,v.1,v,_,(e _).property,rfl,_,(e _).property,rfl,w⟩

include c hi h in
theorem Book.table (r : ModelOf numberTruth (Eliminate.relation H) (Reals V)) :
    Reals V (R5KReflector.table R e (T D E g)) :=
  trim R e _ r (c.labels R D.C.kp) (c.untrimmed R D hi h g)

open OmegaY.PTO.Sentence

omit [Nonempty U] in
include c in
theorem Book.read_label (i j : Num V) :
    decode (Eliminate.relation H) (R5KReflector.labels R e) i j ↔ Mem V (e i).val (e j).val := by
  rw [order_eq]
  exact c.lt _ _

include c hi h in
/-- 同一份键图用于所有带号、键码和端点。 -/
theorem Book.read_table : ∃ r, (∀ p : Num V, ∀ q, Graph.Entry V r p.val q ↔
      Rep D E (key R.M e k p) q) ∧ ∀ l p x y : Num V,
    decode (Eliminate.relation H) (R5KReflector.table R e (T D E g)) (R.pair l p) (R.pair x y) ↔
      l = 0 ∧ R5KReflector.Fits (key R.M e k p) (e x) ∧
      ∃ q, Graph.Entry V r p.val q ∧ R5KPoints.Edge V D.d g q (e x).val (e y).val := by
  obtain ⟨r,b⟩ := keys R D c hi h
  refine ⟨r,b,fun l p x y => ?_⟩
  simp only [b]
  exact R5KReflector.edge R e (T D E g) l p x y

end R5KLabel
