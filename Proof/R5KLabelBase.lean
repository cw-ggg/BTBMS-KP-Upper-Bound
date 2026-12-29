import KPLevels.OmegaK

/-! 用旧头内的满射构造截段的枚举，保留其在整个模型中的集合图。 -/
set_option autoImplicit false
namespace R5KLabel
open OneY.PairPTO.ACA Second
open OmegaY.PTO.Gap Reduct Thin GapStudy.Separation BoundedDef
open OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {u E p : U} {H : HeadData V}

structure Book (H : HeadData V) (E : U) [LinearOrder {x : U // Mem V x E}]
    (e : Num V ≃ {x : U // Mem V x E}) : Prop where
  ord : Head.Ord V E
  lt : ∀ x y : {x : U // Mem V x E}, x < y ↔ Mem V x.val y.val
  graph : ∃ l, ∀ i : Num V, ∀ x : U, Graph.Entry V l i.val x ↔ x = (e i).val

def point (H : HeadData V) {u : U} (hi : Mem V u H.height) : Axis H :=
  (⟨u,.inl hi⟩ : {z : U // Mem V z H.height ∨ z = H.height})

theorem below (hi : Mem V u H.height) (h : Check.Succ V u E) {x : U} (m : Mem V x E) :
    Mem V x H.height := by
  rcases (h x).mp m with l|rfl
  · exact H.height_ord.1 _ hi _ l
  exact hi

def segment (hi : Mem V u H.height) (h : Check.Succ V u E) :
    Set.Iic (point H hi) ≃ {x : U // Mem V x E} where
  toFun x := ⟨x.val.val,(h _).mpr (by
    rcases (show x.val ≤ point H hi from x.property).lt_or_eq with b|b
    · exact .inl b
    exact .inr (congrArg Axis.val b))⟩
  invFun x := ⟨point H (below hi h x.property),le_iff_lt_or_eq.mpr
    (((h _).mp x.property).imp_right (fun q => Axis.injective q))⟩
  left_inv _ := Subtype.ext (Axis.injective rfl)
  right_inv _ := rfl

theorem marked [Nonempty U] (m : Schema.Models V Schema.Marked) (H : HeadData V)
    (lo : Mem V H.omega p) (mid : Mem V p u) (hi : Mem V u H.height) :
    ∃ E, Check.Succ V u E ∧ ∃ (o : LinearOrder {x : U // Mem V x E})
      (e : Num V ≃ {x : U // Mem V x E}), @Book U V H E o e := by
  obtain ⟨M,_⟩ := Schema.marked_models.mp m
  obtain ⟨A,_⟩ := (Bare.plus_models 1).mp (Schema.blocks m 0)
  obtain ⟨E,h⟩ := M.successor u
  have lo' : γ H < point H hi := H.height_ord.2 _ hi _ mid _ lo
  have hi' : point H hi < a H := hi
  obtain ⟨g,d,t⟩ := Enumeration.head_bijection H A.hc lo' hi'
  let f := segment hi h
  letI o := LinearOrder.lift' f.symm f.symm.injective
  let e := d.trans f
  obtain ⟨l,_,r⟩ := M.clean H.omega E g.val
  refine ⟨E,h,o,e,KP.succ_ord ((H.ordinals _).mp hi).2 h,fun _ _ => Iff.rfl,l,?_⟩
  intro i x
  rw [r,and_iff_right ((H.numbers _).mp i.property)]
  constructor
  · rintro ⟨b,c⟩
    exact congrArg Axis.val ((t i (point H (below hi h b)) (below hi h b)).mp c).symm
  rintro rfl
  exact ⟨(e i).property,(t i (d i).val ((d i).property.trans_lt hi')).mpr rfl⟩

variable [LinearOrder {x : U // Mem V x E}] {e : Num V ≃ {x : U // Mem V x E}}

theorem Book.induct [Nonempty U] (c : Book H E e) (M : KP V) :
    Induct (Reals V) (fun x y => e x < e y) := by
  intro P hP step i
  obtain ⟨a,_,ha⟩ := hP
  have read (j : Num V) : Mem V j.val a ↔ P j := Iff.of_eq (congrFun ha j)
  obtain ⟨l,t⟩ := c.graph
  let bad := fun x => ∃ j, Mem V j H.omega ∧ ¬Mem V j a ∧ Graph.Entry V l j x
  have d : Def V {id} bad := by unfold bad; kp_form
  by_contra h
  have b : ∃ x, bad x := ⟨_,_,(H.numbers _).mp i.property,mt (read i).mp h,
    (t i _).mpr rfl⟩
  obtain ⟨x,⟨j,w,q,v⟩,min⟩ := M.minimal (.small d) b
  let n : Num V := ⟨j,(H.numbers _).mpr w⟩
  obtain rfl := (t n x).mp v
  apply q
  apply (read n).mpr
  apply step
  intro y lt
  by_contra neg
  exact min _ ((c.lt _ _).mp lt) ⟨_,(H.numbers _).mp y.property,mt (read y).mp neg,
    (t y _).mpr rfl⟩

end
end R5KLabel
