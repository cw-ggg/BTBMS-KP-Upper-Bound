import R5AdmissibleDomainTheory
import ZThree.DoubleArithmetic

/-! 工作域的三类解释。数与实数配对均按原模型解释。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
noncomputable section
namespace R5NewClock
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {X : Type} {τ : Input D X} {f g h : X → Obj D}
    (A : Frame W)

theorem low : LowCA A.view := by
  intro k p ρ
  cases k with
  | num => exact A.low_ca p ρ
  | real =>
    have e : Plain W (OneArg D) (fun x => A.value ((A.code ρ).bind .real x) p) :=
      A.value_plain p ((A.code_given ρ).bind .real (Mark.id W))
    obtain ⟨x,u,t⟩ := e.fast.sep A.power.1
    let F : A.view.F := ⟨x,u,fun _ m => ((t _).mp m).1⟩
    refine ⟨F,fun y => ?_⟩
    have a := A.value_iff p (ρ.bind .real y)
    erw [A.code_bind] at a
    exact (t _).trans ((and_iff_right y.property).trans a)

theorem ground : Nonempty (Ground A.view) := Local.ground A.numeric (zero_iff.mpr (low A))

variable (B : Ground A.view)

def tags : Env A.view :=
  ⟨cons (fun _ => B.one) B.zero,fun _ => Classical.choice A.view.real,
    fun _ => Classical.choice A.view.fam⟩

def paired (x y z : Obj D) :=
  A.value ((((A.code (tags A B)).bind .real z).bind .real y).bind .real x)
    (GapNext.Strong.Syntax.pair 0 1 2)

theorem paired_plain (a : Mark W τ f) (b : Mark W τ g) (c : Mark W τ h) :
    Plain W τ (fun w => paired A B (f w) (g w) (h w)) :=
  A.value_plain _ ((((A.code_given (tags A B)).bind .real c).bind .real b).bind .real a)

theorem paired_iff (x y z : A.view.R) : paired A B x.val y.val z.val ↔ B.pair x y = z := by
  let ρ := (((tags A B).bind .real z).bind .real y).bind .real x
  have e := A.value_iff (GapNext.Strong.Syntax.pair 0 1 2) ρ
  unfold ρ at e
  erw [A.code_bind,A.code_bind,A.code_bind] at e
  exact e.trans (GapNext.Strong.Syntax.pair_eval B 0 1 2 ρ rfl rfl)

def relation (E : A.view.F) (x y : Obj D) :=
  ∃ z, mem z A.set ∧ paired A B x y z ∧ mem z E.val

theorem relation_plain (E : A.view.F) : LocalRelation W (relation A B E) := by
  intro X τ f g a b
  refine Plain.existsPart false (Mark.const A.power.1) ?_
  intro Y υ π m z c
  exact (paired_plain A B (m.pull a) (m.pull b) c).and (Plain.mem c (Mark.const E.property.1))

theorem relation_iff (E : A.view.F) (x y : A.view.R) :
    relation A B E x.val y.val ↔ B.edge E x y := by
  constructor
  · rintro ⟨z,l,t,v⟩
    have e := (paired_iff A B x y ⟨z,l⟩).mp t
    unfold Ground.edge
    rw [e]
    exact v
  exact fun q => ⟨_,(B.pair x y).property,(paired_iff A B _ _ _).mpr rfl,q⟩

theorem well {I E : A.view.F} (c : RealClock.Clock B I E) :
    Well W I.val (relation A B E) := by
  intro b u t
  obtain ⟨x,l,k⟩ := t
  obtain ⟨z,v,d⟩ := ((Mark.id W).mem (Mark.const u)).sep A.power.1
  let F : A.view.F := ⟨z,v,fun _ m => ((d _).mp m).1⟩
  have a := I.property.2 _ l
  obtain ⟨i,m,n,p⟩ := c.2.2.2 F ⟨⟨x,a⟩,l,(d _).mpr ⟨a,k⟩⟩
  refine ⟨i.val,m,((d _).mp n).2,?_⟩
  intro y s r h
  let j : A.view.R := ⟨y,I.property.2 _ s⟩
  exact p j s ((relation_iff A B E j i).mp r) ((d _).mpr ⟨j.property,h⟩)

def writes (R : Obj D → Obj D → Prop) (z : Obj D) :=
  ∃ x, mem x A.set ∧ ∃ y, mem y A.set ∧ paired A B x y z ∧ R x y

theorem writes_plain {R : Obj D → Obj D → Prop} (d : LocalRelation W R) (u : Mark W τ h) :
    Plain W τ (fun w => writes A B R (h w)) := by
  refine Plain.existsPart false (Mark.const A.power.1) ?_
  intro Y υ π m x a
  refine Plain.existsPart false (Mark.const A.power.1) ?_
  intro Z κ σ n y b
  exact (paired_plain A B (n.pull a) b ((m.trans n).pull u)).and (d (n.pull a) b)

theorem writes_iff (R : Obj D → Obj D → Prop) (x y : A.view.R) :
    writes A B R (B.pair x y).val ↔ R x.val y.val := by
  constructor
  · rintro ⟨a,u,b,v,e,k⟩
    have d := B.pair_eq ((paired_iff A B ⟨a,u⟩ ⟨b,v⟩ _).mp e)
    rw [←d.1,←d.2]
    exact k
  exact fun k => ⟨_,x.property,_,y.property,(paired_iff A B _ _ _).mpr rfl,k⟩

theorem encode {R : Obj D → Obj D → Prop} (d : LocalRelation W R) :
    ∃ F : A.view.F, ∀ z : A.view.R, A.view.upper z F ↔ writes A B R z.val := by
  obtain ⟨z,v,l⟩ := (writes_plain A B d (Mark.id W)).fast.sep A.power.1
  exact ⟨⟨z,v,fun _ m => ((l _).mp m).1⟩,fun x => (l _).trans (and_iff_right x.property)⟩

theorem hasW : R5AdmissibleDomain.HasW B := by
  obtain ⟨E,p⟩ := encode A B (R:=before) (fun _ _ _ _ x y => Plain.before x y)
  have q (x y : A.view.R) : B.edge E x y ↔ before x.val y.val :=
    (p _).trans (writes_iff A B before x y)
  let I : A.view.F := ⟨A.set,A.power.1,fun _ => id⟩
  refine ⟨E,I,fun x => x.property,fun x _ h => Obj.irrefl _ ((q x x).mp h),?_,?_,?_⟩
  · exact fun x y z _ _ _ u v => (q x z).mpr (Obj.trans ((q x y).mp u) ((q y z).mp v))
  · intro x y _ _
    exact (Obj.tri x.val y.val).imp (q x y).mpr (Or.imp Subtype.ext (q y x).mpr)
  rintro Z ⟨x,m,h⟩
  obtain ⟨y,l,k,t⟩ := well_before A.power.1 Z.val Z.property.1 ⟨_,m,h⟩
  exact ⟨⟨y,l⟩,l,k,fun j b e => t _ b ((q j _).mp e)⟩

end R5NewClock
