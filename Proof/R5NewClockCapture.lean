import R5NewClockCut

/-! 以统一的参数槽同时捕获解表和各行严格过去。定义域和关系在截断后任选。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
noncomputable section
namespace R5NewClock.Cut
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D} {K : Space D}
    {X Y : Type} {τ : Input D X} {υ : Input D Y} {π : Y → X}
    {f g h j l : Y → Obj D} {t : Obj D}
    (A : Frame W) (B : Ground A.view)

def restriction (I E F i G : Obj D) :=
  Sub G A.set ∧ A.value (((((A.code (tags A B)).top E).top I).top F).bind .real i |>.top G)
    RealClock.Syntax.cut

theorem restriction_plain (a : Mark W υ f) (b : Mark W υ g) (c : Mark W υ h)
    (u : Mark W υ j) (v : Mark W υ l) :
    Plain W υ (fun y => restriction A B (f y) (g y) (h y) (j y) (l y)) :=
  (Frame.sub_plain v (Mark.const A.power.1)).and
    (A.value_plain _ (((((A.code_given (tags A B)).top b).top a).top c).bind .real u |>.top v))

theorem restriction_iff (I E F G : A.view.F) (i : A.view.R) :
    restriction A B I.val E.val F.val i.val G.val ↔ RealClock.Restricts B I E F i G := by
  let ρ := ((tags A B).top E).top I
  have h := A.value_iff RealClock.Syntax.cut (RealClock.Syntax.atRow ρ F i G)
  unfold RealClock.Syntax.atRow ρ at h
  erw [A.code_top,A.code_bind,A.code_top,A.code_top,A.code_top] at h
  exact (and_iff_right G.property.2).trans (h.trans (RealClock.Syntax.cut_eval B ρ F i G rfl rfl))

/-- 对可打包的任意输入域，一条统一的双极性一级行规则。 -/
def Uniform (W : Scope D) (τ : Input D X) (T : X → Obj D → Obj D → Obj D → Prop) :=
  ∀ ⦃Y : Type⦄ ⦃υ : Input D Y⦄ ⦃π : Y → X⦄, Subst W υ τ π →
    ∀ ⦃f g h⦄, Mark W υ f → Mark W υ g → Mark W υ h →
      ∀ b, Grade W b 1 υ (fun y => T (π y) (f y) (g y) (h y))

variable {T : X → Obj D → Obj D → Obj D → Prop}

def Row (T : X → Obj D → Obj D → Obj D → Prop) (x : X) (I E F i G : Obj D) :=
  restriction A B I E F i G ∧ ∀ z, mem z A.set → (edge A B F i z ↔ T x G i z)

theorem row_grade (s : Schemas W 1) (d : Uniform W τ T) (m : Subst W υ τ π) (a : Mark W υ f)
    (b : Mark W υ g) (c : Mark W υ h) (u : Mark W υ j) (v : Mark W υ l) :
    Grade W false 1 υ (fun y => Row A B T (π y) (f y) (g y) (h y) (j y) (l y)) := by
  have r := s.rules 1 le_rfl
  refine r.both ((restriction_plain A B a b c u v).grade _ _) (r.forallPart false (Mark.const A.power.1) ?_)
  intro Z κ σ n z k
  exact iff_grade s (edge_plain A B (n.pull c) (n.pull u) k) (d (m.trans n) (n.pull v) (n.pull u) k)

def Table (T : X → Obj D → Obj D → Obj D → Prop) (x : X) (I E F : Obj D) :=
  Sub F A.set ∧ ∀ i, mem i I → ∃ G, W.has G ∧ Row A B T x I E F i G

theorem table_grade (s : Obj.Schemas W 1) (d : Uniform W τ T) (m : Subst W υ τ π)
    (a : Mark W υ f) (b : Mark W υ g) (c : Mark W υ h) :
    Grade W false 1 υ (fun y => Table A B T (π y) (f y) (g y) (h y)) := by
  have r := s.rules 1 le_rfl
  refine r.both ((Frame.sub_plain c (Mark.const A.power.1)).grade _ _) (r.forallPart false a ?_)
  intro Z κ σ n i k
  refine (Rules.base W).unbound (R:=fun y =>
    Row A B T (π (σ y)) (f (σ y)) (g (σ y)) (h (σ y)) (i y)) ?_
  let u := Subst.fst W κ
  have l := n.trans u
  exact row_grade A B s d (m.trans l) (l.pull a) (l.pull b) (l.pull c) k.fst
    (Mark.snd W κ)

def Keeps (τ : Input D X) (T : X → Obj D → Obj D → Obj D → Prop) (t : Obj D) :=
  ∀ x, WithinSet t τ x → ∀ I E, mem I t → mem E t →
    (∃ F, W.has F ∧ Table A B T x I E F) →
      ∃ F, mem F t ∧ Sub F A.set ∧ ∀ i, mem i I → ∃ G, mem G t ∧ Row A B T x I E F i G

theorem keeps (s : Prepared W 1 K) (k : Packs τ) (d : Uniform W τ T) :
    Require W K 1 (fun t => Trans t ∧ Keeps A B τ T t) := by
  let P := fun p : (X × Obj D) × Obj D => Table A B T p.1.1 p.1.2 p.2
  let Q := fun p : (((X × Obj D) × Obj D) × Obj D) × Obj D =>
    Row A B T p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2
  let t₁ := extra τ
  let t₂ := extra t₁
  let t₃ := extra t₂
  let t₄ := extra t₃
  let m := ((Subst.fst W τ).trans (Subst.fst W t₁)).trans (Subst.fst W t₂)
  have p := k.up.up.existential (P:=P) s (table_grade A B s.schemas d m
    (Mark.snd W τ).fst.fst (Mark.snd W t₁).fst (Mark.snd W t₂))
  let n := (m.trans (Subst.fst W t₃)).trans (Subst.fst W t₄)
  have q := k.up.up.up.up.existential (P:=Q) s (row_grade A B s.schemas d n
    (Mark.snd W τ).fst.fst.fst.fst (Mark.snd W t₁).fst.fst.fst
    (Mark.snd W t₂).fst.fst (Mark.snd W t₃).fst (Mark.snd W t₄))
  refine ((transitive_requirement s).and s.toWorking (p.and s.toWorking q)).weaken ?_
  rintro t _ ⟨tr,h,l⟩
  refine ⟨tr,?_⟩
  intro x u I E i e w
  have z := (u.bind i).bind e
  obtain ⟨F,v,a,b⟩ := h _ z w
  exact ⟨F,v,a,fun j r => l _ ((z.bind v).bind (tr _ i j r)) (b j r)⟩

def Solves (τ : Input D X) (T : X → Obj D → Obj D → Obj D → Prop) (t : Obj D) :=
  ∀ x, WithinSet t τ x → ∀ I E, Clock A B t I E →
    ∃ F, A.region t F ∧ ∀ i, A.view.upper i I → ∃ G, A.region t G ∧
      RealClock.Restricts B I E F i G ∧ ∀ z, B.edge F i z ↔ T x G.val i.val z.val

theorem solves (s : Prepared W 1 K) (k : Packs τ) (d : Uniform W τ T) :
    Require W K 1 (fun t => Trans t ∧ Detect A B t ∧ Solves A B τ T t) := by
  refine ((keeps A B s k d).and s.toWorking (detect A B s)).weaken ?_
  rintro t g ⟨⟨tr,l⟩,b⟩
  refine ⟨tr,b,?_⟩
  intro x u I E c
  obtain ⟨i,e,v⟩ := (reflect_clock A B g.has b).mp c
  have localRow : DeltaRow W (T x) := fun _ υ _ _ _ h j l =>
    d (Subst.constant (u.active g.has) υ) h j l
  obtain ⟨F,a⟩ := solve_delta A B localRow s.schemas v
  have w : Table A B T x I.val E.val F.val := by
    refine ⟨F.property.2,?_⟩
    intro j m
    let J : A.view.R := ⟨j,I.property.2 _ m⟩
    obtain ⟨G,r,q⟩ := a J m
    refine ⟨_,G.property.1,(restriction_iff A B I E F G J).mpr r,?_⟩
    exact fun y n => (relation_iff A B F J ⟨y,n⟩).trans (q _)
  obtain ⟨f,j,p,o⟩ := l x u _ _ i e ⟨_,F.property.1,w⟩
  let L : A.view.F := ⟨f,Scope.down g.has j,p⟩
  refine ⟨L,j,?_⟩
  intro y m
  obtain ⟨z,r,h,q⟩ := o y.val m
  let G : A.view.F := ⟨z,Scope.down g.has r,h.1⟩
  exact ⟨G,r,(restriction_iff A B I E L G y).mp h,fun a =>
    (relation_iff A B L y a).symm.trans (q _ a.property)⟩

end R5NewClock.Cut
