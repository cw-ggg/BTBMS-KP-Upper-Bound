import R5KLowerGapSingle

/-! Closed-price part of 甲 §5.2 and the repeated allocation in 乙二. -/
set_option autoImplicit false
namespace R5KLowerGap.Graph
open BTBMS Ordinal GapStudy.Separation OmegaY.PTO.Gap.Thin R4Logic
variable {X : Type} [LinearOrder X] {b : X} (G : Graph b)

def Batch := ∀ {u v q}, G.edge q u v → mark < q → u < v →
    ∀ (S : Finset X), u ∈ S → (∀ x ∈ S, x < v) → ∀ I : Finset ℕ,
    ∃ f : X → X, StrictMonoOn f S ∧ (∀ x ∈ S, f x < u) ∧ (∀ x ∈ S, x < u → f x = x) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ i ∈ I, G.edge (J i) x y → G.edge (J i) (f x) (f y)) ∧
      (∀ x ∈ S, ∀ i ∈ I, J i < q → G.edge (J i) x v → G.edge (J i) (f x) u)

variable {G} {u v : X} {q : Key}

theorem place (g : G.Batch) (e : G.edge q u v) (uv : u < v)
    {i : ℕ} (cheap : J i < q) (pay : G.edge (J i) u v)
    (S : Finset X) (l : ∀ x ∈ S, x < u) (I : Finset ℕ) :
    ∃ z, z < u ∧ G.edge (J i) z u ∧ (∀ x ∈ S, x < z) ∧
      ∀ x ∈ S, ∀ j ∈ I, G.edge (J j) x u → G.edge (J j) x z := by
  obtain ⟨f,m,t,a,h,k⟩ := g e ((between i).1.trans cheap) uv (insert u S)
    (Finset.mem_insert_self ..) (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|r
      · exact uv
      exact (l _ r).trans uv) (insert i I)
  have um := Finset.mem_insert_self u S
  refine ⟨_,t _ um,k _ um _ (Finset.mem_insert_self ..) cheap pay,?_,?_⟩
  · intro x hx
    have z : x ∈ insert u S := Finset.mem_insert_of_mem hx
    exact (a _ z (l _ hx)).symm.trans_lt (m z um (l _ hx))
  intro x hx j hj r
  have z : x ∈ insert u S := Finset.mem_insert_of_mem hx
  simpa only [a _ z (l _ hx)] using h x z _ um j (Finset.mem_insert_of_mem hj) r

theorem allocate (g : G.Batch) (e : G.edge q u v) (uv : u < v)
    {i : ℕ} (cheap : J i < q) (pay : G.edge (J i) u v)
    (S : Finset X) (l : ∀ x ∈ S, x < u) (I : Finset ℕ) :
    ∃ z x, z < x ∧ x < u ∧ G.edge (J i) z x ∧ G.edge (J i) z u ∧ G.edge (J i) x u ∧
      (∀ a ∈ S, a < z) ∧ ∀ a ∈ S, ∀ j ∈ I, G.edge (J j) a u → G.edge (J j) a x := by
  obtain ⟨z,zu,h,m,_⟩ := place g e uv cheap pay S l I
  obtain ⟨x,xu,k,n,t⟩ := place g e uv cheap pay (insert z S) (by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|w
    · exact zu
    exact l _ w) (insert i I)
  have hz := Finset.mem_insert_self z S
  exact ⟨z,x,n _ hz,xu,t _ hz _ (Finset.mem_insert_self ..) h,h,k,m,
    fun a ha j hj => t a (Finset.mem_insert_of_mem ha) j (Finset.mem_insert_of_mem hj)⟩

theorem noBatch : ¬ Single.graph.Batch := by
  intro g
  obtain ⟨e,m⟩ := Single.missed
  obtain ⟨f,_,h,_⟩ := g e (between _).1 (Single.before _) {Single.slot 0}
    (Finset.mem_singleton_self _) (by simp [Single.before]) ∅
  exact m ⟨_,h _ (Finset.mem_singleton_self _)⟩

#print axioms allocate
#print axioms noBatch
end R5KLowerGap.Graph
