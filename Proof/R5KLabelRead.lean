import R5KLabelBase
import R5KVectorDigits
import R5KReflectorRead

/-! 把可在集合模型内检验的二元条件，沿数域的配对投影读成实数。 -/
set_option autoImplicit false
namespace R5KLabel
open OneY.PairPTO.ACA Second
open OmegaY.PTO.Gap Reduct Thin GapStudy.Separation BoundedDef
open R5KReflector
variable {U : Type} {V : ℕ → U → U → Prop} {E : U} {H : HeadData V}

theorem project {l : U} {f : Num V → Num V}
    (h : ∀ i j : Num V, Graph.Entry V l i.val j.val ↔ j = f i) (i : Num V) (P : U → Prop) :
    (∃ x, Mem V x H.omega ∧ Graph.Entry V l i.val x ∧ P x) ↔ P (f i).val := by
  constructor
  · rintro ⟨x,w,v,p⟩
    have a := congrArg Subtype.val ((h i ⟨x,(H.numbers _).mpr w⟩).mp v)
    exact a ▸ p
  exact fun p => ⟨_,(H.numbers _).mp (f i).property,(h _ _).mpr rfl,p⟩

variable [LinearOrder (Num V)] [Zero (Num V)] [LinearOrder {x : U // Mem V x E}]
  {e : Num V ≃ {x : U // Mem V x E}} (c : Book H E e) (R : RawModel (Eliminate.relation H))
variable [Nonempty U] (M : KP V)

include M in
theorem pull (P : U → U → Prop) (d : Def V (up {id} id) (fun z : U × U => P z.1 z.2))
    {Q : Num V → Prop} (r : ∀ z, P (R.left z).val (R.right z).val ↔ Q z) : Reals V Q := by
  obtain ⟨B⟩ := R5KVector.digits R.toRaw
  obtain ⟨v,h⟩ := M.relation H.omega H.omega (R:=P) (.bounded d)
  let p := fun z => ∃ i, Mem V i H.omega ∧ Graph.Entry V B.left z i ∧
    ∃ j, Mem V j H.omega ∧ Graph.Entry V B.right z j ∧ Graph.Entry V v i j
  obtain ⟨a,b⟩ := M.separate H.omega (P:=p) (by unfold p; kp_form)
  refine ⟨a,fun _ l => (H.numbers _).mpr ((b _).mp l).1,funext fun z => propext ?_⟩
  unfold p at b
  unfold Reduct.read
  rw [b,and_iff_right ((H.numbers _).mp z.property),project B.fst z,project B.snd z,h,
    and_iff_right ((H.numbers _).mp (R.left z).property),
    and_iff_right ((H.numbers _).mp (R.right z).property),r]

include c M in
theorem Book.labels : Reals V (R5KReflector.labels R e) := by
  obtain ⟨l,t⟩ := c.graph
  let P := fun i j => ∃ x, Mem V x E ∧ Graph.Entry V l i x ∧
    ∃ y, Mem V y E ∧ Graph.Entry V l j y ∧ Mem V x y
  apply pull R M P (by unfold P; kp_form)
  intro z
  rw [R5KReflector.labels,c.lt]
  simp only [P,t]
  exact ⟨fun ⟨_,_,rfl,_,_,rfl,a⟩ => a,fun a =>
    ⟨_,(e _).property,rfl,_,(e _).property,rfl,a⟩⟩

include c M in
theorem Book.induct_decode : Induct (Reals V)
    (OmegaY.PTO.Sentence.decode (Eliminate.relation H) (R5KReflector.labels R e)) := by
  rw [order_eq]
  exact c.induct M

include c M in
theorem Book.place {n : Num V} {f : U} (p : I n → {x : U // Mem V x E})
    (dom : Graph.OnDomain V f n.val) (read : ∀ i, Graph.Entry V f i.val.val (p i).val) :
    Reals V (fun z => ∃ i : I n, R.left z = i.val ∧ e (R.right z) = p i) := by
  obtain ⟨l,t⟩ := c.graph
  let P := fun i j => Mem V i n.val ∧ ∃ x, Mem V x E ∧ Graph.Entry V l j x ∧ Graph.Entry V f i x
  apply pull R M P (by unfold P; kp_form)
  intro z
  have lt : R.left z < n ↔ Mem V (R.left z).val n.val := by rw [← R5KVector.less H,R.less]
  constructor
  · rintro ⟨a,x,_,u,v⟩
    obtain rfl := (t _ _).mp u
    exact ⟨⟨_,lt.mpr a⟩,rfl,Subtype.ext (dom.single v (read ⟨_,lt.mpr a⟩))⟩
  rintro ⟨i,b,d⟩
  refine ⟨lt.mp (b.symm ▸ i.property),_,(e (R.right z)).property,(t _ _).mpr rfl,?_⟩
  rw [b,d]
  exact read i

end R5KLabel
