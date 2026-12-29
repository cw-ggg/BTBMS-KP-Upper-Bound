import R5NewClockHull

/-! 任意外部有限张真实低型公式在同一截断上获得概括和时钟解。
所有自由族参数和时钟在取得这个集合之后指定。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
noncomputable section
namespace R5NewClock.Cut
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj GapStudy.ThreeSort.Tagged
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D} {K : Space D}
    {X : Type} {τ : Input D X} {a : Obj D}
    (A : Frame W) (B : Ground A.view)

def LowOn (p : Low) (t : Obj D) :=
  ∀ ρ, fixed (A.region t) ρ (lowWidth p) → ∃ F, A.region t F ∧
    ∀ x, A.view.upper x F ↔ p.eval (ρ.bind .real x)

def Recurse (p : Low) (t : Obj D) :=
  ∀ ρ, fixed (A.region t) ρ (lowWidth p) → ∀ I E, Clock A B t I E →
    ∃ F, A.region t F ∧ ∀ i, A.view.upper i I → ∃ G, A.region t G ∧
      RealClock.Restricts B I E F i G ∧ ∀ x, B.edge F i x ↔ p.eval (RealClock.input ρ i x G)

def eval (p : Low) (σ : X → Fields D) (x : X) (b i z : Obj D) :=
  A.value ((((σ x).top b).bind .real i).bind .real z) p

theorem eval_uniform (p : Low) {σ : X → Fields D} (h : Fields.Given W τ σ) :
    Uniform W τ (eval A p σ) := by
  intro Y υ π m f g j u v w b
  exact (A.value_plain p ((((h.pull m).top u).bind .real v).bind .real w)).grade b 1

theorem for_low (s : Prepared W 1 K) (p : Low) : Require W K 1
    (fun t => A.HoldsBase t → LowOn A p t ∧ Recurse A B p t) := by
  obtain ⟨X,τ,σ,k,v,q⟩ := Fields.pack D W (lowWidth p)
  let P := fun x y => A.value ((σ x).bind .real y) p
  have d : Test W τ P := by
    intro Y υ π m f u b
    exact (A.value_plain p ((v.pull m).bind .real u)).grade b 1
  have e := outputs s k d A.power.1
  have r := solves A B s k (eval_uniform A p v)
  refine (e.and s.toWorking r).weaken ?_
  rintro t g ⟨l,_,_,o⟩ h
  constructor
  · intro ρ b
    obtain ⟨x,u,m⟩ := q t _ (A.code_inside h b) h.some
    obtain ⟨y,w,n,j⟩ := l x u
    refine ⟨⟨y,Scope.down g.has w,n⟩,w,?_⟩
    intro z
    have a := A.value_iff p (ρ.bind .real z)
    erw [A.code_bind] at a
    exact (j _ z.property).trans ((A.low_transport p (m.bind .real z.val)).trans a)
  intro ρ b I E c
  obtain ⟨x,u,m⟩ := q t _ (A.code_inside h b) h.some
  obtain ⟨F,w,j⟩ := o x u I E c
  refine ⟨F,w,?_⟩
  intro i l
  obtain ⟨G,a,y,k⟩ := j i l
  refine ⟨G,a,y,?_⟩
  intro z
  have f := A.value_iff p (RealClock.input ρ i z G)
  unfold RealClock.input at f
  erw [A.code_bind,A.code_bind,A.code_top] at f
  exact (k z).trans ((A.low_transport p (((m.top G.val).bind .real i.val).bind .real z.val)).trans f)

theorem finite (s : Prepared W 1 K) (l : W.has a) (ps : List Low) :
    ∃ t, Hull A B K a t ∧ LowRealCA A.view ∧
      ∀ p ∈ ps, LowOn A p t ∧ Recurse A B p t := by
  have m := Require.for_list s.toWorking
    (fun p t => A.HoldsBase t → LowOn A p t ∧ Recurse A B p t) ps (fun p _ => for_low A B s p)
  obtain ⟨t,h,k⟩ := realize A B s l m
  exact ⟨t,h,A.low_ca,fun p v => k p v h.base⟩

end R5NewClock.Cut
