import R5NewClockView

/-! 从一条局部可定义的行规则构造解表。规则的三个输入分别为交织的
严格过去、当前行、实数变量。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
noncomputable section
namespace R5NewClock
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {X : Type} {τ : Input D X} {f g h : X → Obj D}
    {a b i y z : Obj D}

def LocalRow (W : Scope D) (T : Obj D → Obj D → Obj D → Prop) :=
  ∀ ⦃X : Type⦄ ⦃τ : Input D X⦄ ⦃f g h⦄, Mark W τ f → Mark W τ g → Mark W τ h →
    Plain W τ (fun w => T (f w) (g w) (h w))

def bit (a i x : Obj D) := ∃ y, before y a ∧ At a i y ∧ mem x y

theorem bit_plain : LocalRow W bit := by
  intro X τ f g h u v w
  refine Plain.existsPart true u ?_
  intro Y υ π m y k
  exact (Plain.entry (m.pull u) (m.pull v) k).and (Plain.mem (m.pull w) k)

variable (A : Frame W) (B : Ground A.view) (I E : A.view.F)

def past (a i z : Obj D) :=
  writes A B (fun j x => mem j I.val ∧ relation A B E j i ∧ bit a j x) z

theorem past_plain : LocalRow W (past A B I E) := by
  intro X τ f g h u v w
  refine Plain.existsPart false (Mark.const A.power.1) ?_
  intro Y υ π m j c
  refine Plain.existsPart false (Mark.const A.power.1) ?_
  intro Z κ σ n x d
  let t := m.trans n
  exact (paired_plain A B (n.pull c) d (t.pull w)).and
    ((Plain.mem (n.pull c) (Mark.const I.property.1)).and
    ((relation_plain A B E (n.pull c) (t.pull v)).and (bit_plain (t.pull u) (n.pull c) d)))

theorem past_align (l : Align I.val (relation A B E) i a b) :
    past A B I E a i = past A B I E b i := by
  have e (j x : Obj D) (p : mem j I.val) (q : relation A B E j i) : bit a j x ↔ bit b j x := by
    constructor
    · rintro ⟨y,_,u,k⟩
      have v := (l j p q y).mp u
      exact ⟨y,v.bounds.2,v,k⟩
    rintro ⟨y,_,u,k⟩
    have v := (l j p q y).mpr u
    exact ⟨y,v.bounds.2,v,k⟩
  unfold past
  exact congrArg (writes A B) (funext fun j => funext fun x => propext
    (and_congr_right fun p => and_congr_right fun q => e j x p q))

def sectionOf (P : Obj D → Prop) (y : Obj D) :=
  Sub y A.set ∧ ∀ x, mem x A.set → (mem x y ↔ P x)

theorem section_plain {T : Obj D → Obj D → Obj D → Prop} (d : LocalRow W T)
    (u : Mark W τ f) (v : Mark W τ g) (w : Mark W τ h) :
    Plain W τ (fun x => sectionOf A (T (f x) (g x)) (h x)) := by
  refine (Frame.sub_plain w (Mark.const A.power.1)).and ?_
  refine Plain.forallPart false (Mark.const A.power.1) ?_
  intro Y υ π m x l
  exact (Plain.mem l (m.pull w)).iff (d (m.pull u) (m.pull v) l)

theorem section_exists {T : Obj D → Obj D → Obj D → Prop} (d : LocalRow W T)
    (u : W.has a) (v : W.has i) : ∃ y, W.has y ∧ sectionOf A (T a i) y := by
  obtain ⟨y,w,e⟩ := (d (Mark.const u) (Mark.const v) (Mark.id W)).fast.sep A.power.1
  exact ⟨y,w,fun _ m => ((e _).mp m).1,fun _ m => (e _).trans (and_iff_right m)⟩

theorem section_unique {P : Obj D → Prop} (p : sectionOf A P y) (q : sectionOf A P z) : y=z := by
  refine extensional fun x => ⟨fun k => ?_,fun k => ?_⟩
  · exact (q.2 x (p.1 x k)).mpr ((p.2 x (p.1 x k)).mp k)
  exact (p.2 x (q.1 x k)).mpr ((q.2 x (q.1 x k)).mp k)

variable {T : Obj D → Obj D → Obj D → Prop}
/-- 双极性的一级定义允许把真、假分别用存在核验包表示。 -/
def DeltaRow (W : Scope D) (T : Obj D → Obj D → Obj D → Prop) :=
  ∀ ⦃X : Type⦄ ⦃τ : Input D X⦄ ⦃f g h⦄, Mark W τ f → Mark W τ g → Mark W τ h →
    ∀ b, Grade W b 1 τ (fun w => T (f w) (g w) (h w))

theorem local_delta (d : LocalRow W T) : DeltaRow W T :=
  fun _ _ _ _ _ u v w b => (d u v w).grade b 1

theorem iff_grade {P Q : X → Prop} (s : Schemas W 1) (p : Plain W τ P)
    (q : ∀ b, Grade W b 1 τ Q) : Grade W false 1 τ (fun x => P x ↔ Q x) := by
  have r := s.rules 1 le_rfl
  exact (r.either (r.both (p.grade _ _) (q false))
    (r.both (p.neg.grade _ _) (q true).neg)).congr fun _ _ => by tauto

theorem section_grade (s : Schemas W 1) (d : DeltaRow W T)
    (u : Mark W τ f) (v : Mark W τ g) (w : Mark W τ h) :
    Grade W false 1 τ (fun x => sectionOf A (T (f x) (g x)) (h x)) := by
  have r := s.rules 1 le_rfl
  refine r.both ((Frame.sub_plain w (Mark.const A.power.1)).grade _ _) ?_
  refine r.forallPart false (Mark.const A.power.1) ?_
  intro Y υ π m x l
  exact iff_grade s (Plain.mem l (m.pull w)) (d (m.pull u) (m.pull v) l)

theorem section_delta (s : Schemas W 1) (d : DeltaRow W T)
    (u : W.has a) (v : W.has i) : ∃ y, W.has y ∧ sectionOf A (T a i) y := by
  have p := d (Mark.const u) (Mark.const v) (Mark.id W) false
  obtain ⟨y,w,e⟩ := (s.rules 1 le_rfl).sep p A.power.1
  exact ⟨y,w,fun _ m => ((e _).mp m).1,fun _ m => (e _).trans (and_iff_right m)⟩

def step (T : Obj D → Obj D → Obj D → Prop) (a i y : Obj D) :=
  ∃ b, W.has b ∧ sectionOf A (past A B I E a i) b ∧ sectionOf A (T b i) y

theorem equations (s : Schemas W 1) (d : DeltaRow W T) (c : RealClock.Clock B I E) :
    Equations W I.val (relation A B E) (step A B I E T) := by
  refine ⟨I.property.1,relation_plain A B E,well A B c,?_,?_,?_,?_⟩
  · intro X τ f g h u v w
    refine (Rules.base W).unbound (R:=fun x b =>
      sectionOf A (past A B I E (f x) (g x)) b ∧ sectionOf A (T b (g x)) (h x)) ?_
    have l := Mark.snd W τ
    exact (s.rules 1 le_rfl).both ((section_plain A (past_plain A B I E) u.fst v.fst l).grade _ _)
      (section_grade A s d l v.fst w.fst)
  · intro a b i y _ _ _ _ l
    unfold step
    rw [past_align A B I E l]
  · rintro a i y z _ _ _ _ ⟨b,_,p,l⟩ ⟨b',_,q,t⟩
    obtain rfl := section_unique A p q
    exact section_unique A l t
  intro a i u _ m _
  have v := Scope.down I.property.1 m
  obtain ⟨b,w,l⟩ := section_exists A (past_plain A B I E) u v
  obtain ⟨y,k,t⟩ := section_delta A s d w v
  exact ⟨y,k,b,w,l,t⟩

end R5NewClock
