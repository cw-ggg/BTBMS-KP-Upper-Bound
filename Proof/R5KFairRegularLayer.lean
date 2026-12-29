import R5KFairRegularBoundary
/-! The same cofinite input layer defeats every proposed collection. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairRegular
open R5KFairCompile hiding member
open Function R5KLogic R5KLowerGap R5KFairFamilies
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KLowerRestart.FairRun (X graph)

variable {q : Formula} {σ : ℕ → U}

def Hit (σ : ℕ → U) (q : Formula) (z : U) (x : Obj) :=
  ∃ (r : Reg x) (y : U), Mem V y z ∧ Real (update (update σ 0 ⟨x,r⟩) 1 y) q

def Cover (σ : ℕ → U) (q : Formula) (s : Set Obj) := ∃ z, ∀ x ∈ s, Hit σ q z x

theorem Cover.finite_union {α : Type} {s : Set α} {g : α → Set Obj} (fin : s.Finite)
    (h : ∀ i ∈ s, Cover σ q (g i)) : Cover σ q (⋃ i ∈ s, g i) := by
  classical
  induction s,fin using Set.Finite.induction_on with
  | empty => exact ⟨small,by simp⟩
  | @insert i s _ _ ih =>
    obtain ⟨z,a⟩ := h _ (Set.mem_insert i _)
    obtain ⟨t,b⟩ := ih (fun j m => h j (Set.mem_insert_of_mem _ m))
    obtain ⟨p,r⟩ := pair z t
    obtain ⟨u,e⟩ := union_set p
    refine ⟨u,fun x m => ?_⟩
    rw [Set.biUnion_insert] at m
    rcases m with m|m
    · obtain ⟨f,y,k,l⟩ := a x m
      exact ⟨f,y,(e _).mpr ⟨_,(r _).mpr (.inl rfl),k⟩,l⟩
    obtain ⟨f,y,k,l⟩ := b x m
    exact ⟨f,y,(e _).mpr ⟨_,(r _).mpr (.inr rfl),k⟩,l⟩

theorem Cover.join {s t : Set Obj} (a : Cover σ q s) (b : Cover σ q t) : Cover σ q (s ∪ t) := by
  let g := fun i : Bool => if i then s else t
  have h : ∀ i ∈ Set.univ, Cover σ q (g i) := by intro i _; cases i; exact b; exact a
  obtain ⟨z,e⟩ := Cover.finite_union Set.finite_univ h
  refine ⟨z,fun x m => e _ ?_⟩
  rcases m with m|m
  · exact Set.mem_biUnion (Set.mem_univ true) m
  exact Set.mem_biUnion (Set.mem_univ false) m

def domain (σ : ℕ → U) := col (σ 2).val

theorem Gap.finite (g : Gap σ q) {s : Set Obj} (fin : s.Finite) (sub : s ⊆ domain σ) :
    Cover σ q s := by
  have h : ∀ x ∈ s, Cover σ q ({x} : Set Obj) := by
    intro x m
    have r := (σ 2).property.inv (sub m)
    obtain ⟨y,e⟩ := g.1 ⟨x,r⟩ (sub m)
    obtain ⟨z,a⟩ := pair y y
    exact ⟨z,by rintro _ rfl; exact ⟨r,y,(a y).mpr (.inl rfl),e⟩⟩
  simpa using Cover.finite_union (g := fun x => {x}) fin h

theorem Gap.bad_layer (g : Gap σ q) : ∃ k, (layer k \ domain σ).Finite ∧
    ¬Cover σ q (domain σ ∩ layer k) := by
  by_contra! h
  obtain ⟨l,u,v⟩ := columns (σ 2).val
  have a := g.finite u Set.sdiff_subset
  have t := Cover.finite_union (g := fun k => domain σ ∩ layer k) l.finite_toSet
    (fun k m => h k (v.subset (fun _ j => ⟨⟨k,m,j.1⟩,j.2⟩)))
  obtain ⟨z,r⟩ := a.join t
  obtain ⟨x,m,b⟩ := g.2 z
  have e : x.val ∈ (domain σ \ lanes l) ∪ ⋃ k ∈ (↑l : Set ℕ), domain σ ∩ layer k := by
    by_cases n : x.val ∈ lanes l
    · obtain ⟨k,j,d⟩ := n; exact .inr (Set.mem_biUnion j ⟨m,d⟩)
    exact .inl ⟨m,n⟩
  obtain ⟨_,y,j,k⟩ := r x.val e
  exact b y j k

def Escape (σ : ℕ → U) (q : Formula) (k : ℕ) := (layer k \ domain σ).Finite ∧
  ∀ (z : U) (n : ℕ), ∃ i ≥ n, tower k i ∈ domain σ ∧ ¬Hit σ q z (tower k i)

theorem Gap.escape (g : Gap σ q) : ∃ k, Escape σ q k := by
  obtain ⟨k,u,v⟩ := g.bad_layer
  refine ⟨k,u,fun z n => ?_⟩
  by_contra! h
  let s := domain σ ∩ tower k '' {i | i < n}
  have a : Cover σ q s := g.finite (((Set.finite_lt_nat n).image _).inter_of_right _)
    Set.inter_subset_left
  have b : Cover σ q (domain σ ∩ tower k '' {i | n ≤ i}) := by
    refine ⟨z,?_⟩
    rintro _ ⟨m,i,j,rfl⟩
    exact h i j m
  obtain ⟨t,e⟩ := a.join b
  apply v
  refine ⟨t,?_⟩
  rintro _ ⟨m,i,rfl⟩
  apply e
  rcases lt_or_ge i n with j|j
  · exact .inl ⟨m,i,j,rfl⟩
  exact .inr ⟨m,i,j,rfl⟩

end R5KFairRegular
