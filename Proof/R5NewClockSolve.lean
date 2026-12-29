import R5NewClockRows

/-! 对齐原时钟的严格过去、参数槽及解方程。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
noncomputable section
namespace R5NewClock
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    (A : Frame W) (B : Ground A.view) {I E F : A.view.F}
    {a b : Obj D} {i : A.view.R}

theorem restriction (t : ∀ z : A.view.R, A.view.upper z F ↔ writes A B (bit a) z.val)
    (u : W.has b) (l : sectionOf A (past A B I E a i.val) b) :
    RealClock.Restricts B I E F i ⟨b,u,l.1⟩ := by
  intro z
  refine (l.2 z.val z.property).trans ?_
  constructor
  · rintro ⟨j,m,x,n,p,k,r,v⟩
    let J : A.view.R := ⟨j,m⟩
    let X : A.view.R := ⟨x,n⟩
    exact ⟨(t z).mpr ⟨j,m,x,n,p,v⟩,J,k,(relation_iff A B E J i).mp r,
      X,(paired_iff A B J X z).mp p⟩
  rintro ⟨w,j,k,r,x,e⟩
  have v : bit a j.val x.val := (writes_iff A B _ j x).mp ((t _).mp (e.symm ▸ w))
  exact ⟨_,j.property,_,x.property,(paired_iff A B j x z).mpr e,k,
    (relation_iff A B E j i).mpr r,v⟩

/-- 对任意双极性一级三元行规则，严格过去以同一实数配对编码。 -/
theorem solve_delta {T : Obj D → Obj D → Obj D → Prop} (d : DeltaRow W T)
    (s : Schemas W 1) (c : RealClock.Clock B I E) :
    ∃ F : A.view.F, ∀ i, A.view.upper i I → ∃ G, RealClock.Restricts B I E F i G ∧
      ∀ x, B.edge F i x ↔ T G.val i.val x.val := by
  have e := equations A B I E s d c
  obtain ⟨a,u,h,r⟩ := e.solve s
  obtain ⟨F,t⟩ := encode A B (R:=bit a) (fun _ _ _ _ x y => bit_plain (Mark.const u) x y)
  refine ⟨F,?_⟩
  intro i m
  obtain ⟨y,_,k⟩ := r i.val m
  obtain ⟨b,v,l,q⟩ := (h.read k).2.2
  refine ⟨⟨b,v,l.1⟩,restriction A B t v l,?_⟩
  intro x
  refine ((t _).trans (writes_iff A B (bit a) i x)).trans ?_
  refine Iff.trans (b:=mem x.val y) ?_ (q.2 _ x.property)
  constructor
  · rintro ⟨z,_,p,w⟩
    exact (e.agree u u h h p k) ▸ w
  exact fun w => ⟨y,k.bounds.2,k,w⟩

theorem solve {T : Obj D → Obj D → Obj D → Prop} (d : LocalRow W T)
    (s : Schemas W 1) (c : RealClock.Clock B I E) :
    ∃ F : A.view.F, ∀ i, A.view.upper i I → ∃ G, RealClock.Restricts B I E F i G ∧
      ∀ x, B.edge F i x ↔ T G.val i.val x.val := solve_delta A B (local_delta d) s c

def formula (p : Low) (ρ : Env A.view) (b i x : Obj D) :=
  A.value ((((A.code ρ).top b).bind .real i).bind .real x) p

theorem formula_plain (p : Low) (ρ : Env A.view) : LocalRow W (formula A p ρ) := by
  intro X τ f g h u v w
  exact A.value_plain p ((((A.code_given ρ).top u).bind .real v).bind .real w)

theorem scheme (s : Schemas W 1) : RealClock.Scheme B := by
  intro I E c p ρ
  obtain ⟨F,t⟩ := solve A B (formula_plain A p ρ) s c
  refine ⟨F,?_⟩
  intro i m
  obtain ⟨G,l,q⟩ := t i m
  refine ⟨G,l,?_⟩
  intro x
  have h := A.value_iff p (RealClock.input ρ i x G)
  unfold RealClock.input at h
  erw [A.code_bind,A.code_bind,A.code_top] at h
  exact (q x).trans h

end R5NewClock
