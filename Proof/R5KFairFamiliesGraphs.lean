import R5KFairFamiliesSets

/-! Closure of the actual columns and bounds on the graphs they contain. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairFamilies
open R5KFairCompile Function R5KLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic

theorem pair_off {p x y : Obj} (h : Graph.Pair rel p x y) : p ∉ W := by
  obtain ⟨s,d,a,b,c⟩ := h
  rintro ⟨n,rfl⟩
  obtain ⟨_,lt,_⟩ := (num_mem _ _).mp ((c s).mpr (.inl rfl))
  have zero := (c (num 0)).mp ((num_mem _ _).mpr ⟨0,by omega,rfl⟩)
  have non : member x (num 0) := by
    rcases zero with e|e
    · rw [e]; exact (a x).mpr (.inl rfl)
    rw [e]; exact (b x).mpr (.inl rfl)
  obtain ⟨_,t,_⟩ := (num_mem _ _).mp non; omega

theorem diagonal {p x y : Obj} (h : Graph.Pair rel p x y) (g : p ∈ ground) :
    x = y ∧ (x ∈ ground ∨ x = num 0) := by
  obtain ⟨k,i,rfl⟩ := g
  cases k with
  | zero => exact (pair_off h ⟨i+1,rfl⟩).elim
  | succ k =>
    obtain ⟨s,d,a,b,c⟩ := h
    have e : s = tower k i := (one_mem _ _).mp ((c s).mpr (.inl rfl))
    have t : d = tower k i := (one_mem _ _).mp ((c d).mpr (.inr rfl))
    have p : member y s := by rw [e,← t]; exact (b y).mpr (.inr rfl)
    refine ⟨(or_self_iff.mp ((a y).mp p)).symm,?_⟩
    have m : member x (tower k i) := by rw [← e]; exact (a x).mpr (.inl rfl)
    cases k with
    | zero =>
      obtain ⟨j,_,rfl⟩ := (num_mem _ (i+1)).mp m
      cases j with
      | zero => exact .inr rfl
      | succ j => exact .inl (tower_ground 0 j)
    | succ k => rw [tower,one_mem] at m; subst x; exact .inl (tower_ground _ _)

def moved (f : Obj) := ⋃ p ∈ col f \ ground, {x | ∃ y, Graph.Pair rel p x y}

theorem moved_finite (f : Obj) : (moved f).Finite := by
  apply (off f).biUnion
  intro p _
  apply Set.Subsingleton.finite
  rintro x ⟨_,u⟩ y ⟨_,v⟩; exact (u.injective v).1

theorem moved_or_eq {x y f : Obj} (h : Graph.Entry rel f x y) : x ∈ moved f ∨ x = y := by
  obtain ⟨p,m,e⟩ := h
  by_cases t : p ∈ ground
  · exact .inr (diagonal e t).1
  exact .inl (Set.mem_biUnion ⟨m,t⟩ ⟨y,e⟩)

theorem no_test (f : Obj) : ¬Graph.Surj rel f (atom 0) (atom 1) := by
  intro h
  let D := insert (atom 0) (moved f ∩ W)
  haveI : Finite D := (((moved_finite f).inter_of_left W).insert (atom 0)).to_subtype
  have src {x y} (a : Graph.Entry rel f x y) : x ∈ W := by
    obtain ⟨p,m,t⟩ := a
    obtain ⟨i,_,u,r⟩ := h.1.1 _ m
    rw [(t.injective r).1]; exact (omega_iff _).mp u
  have step (y : D) : ∃ x : D, Graph.Entry rel f x.val y.val := by
    obtain ⟨x,a⟩ := (h.2 y).mp ((large_iff _).mpr (y.property.imp id And.right))
    have m : x ∈ D := by
      rcases moved_or_eq a with r|rfl
      · exact .inr ⟨r,src a⟩
      exact y.property
    exact ⟨⟨x,m⟩,a⟩
  choose g e using step
  have inj : Injective g := by
    intro x y eq
    have a := e x; rw [eq] at a
    obtain ⟨_,_,t⟩ := h.1.2 _ ((omega_iff _).mpr (src a))
    exact Subtype.ext ((t _ a).trans (t _ (e y)).symm)
  obtain ⟨y,t⟩ := Finite.surjective_of_injective inj ⟨atom 0,.inl rfl⟩
  have m := src (e y); rw [t] at m; exact omega_out m

theorem no_table {u f : Obj} (n : NumberSet rel u) : ¬R4Logic.table rel u f := by
  intro h
  obtain ⟨x,_,m,inj⟩ := R5KLowerGap.Names.numerals n
  have req (i : ℕ) : ∃ p, p ∈ moved f ∧ Graph.Pair rel p (x (i+1)) (x 0) := by
    obtain ⟨y,_,⟨z,k,p,a,b⟩,_⟩ := h.2 _ (m (i+1)) _ (m 0)
    have out : z ∉ ground := by
      intro g
      rcases (diagonal b g).2 with t|e
      · exact Nat.succ_ne_zero i (inj (diagonal a t).1)
      exact pair_off a ⟨0,e.symm⟩
    exact ⟨p,Set.mem_biUnion ⟨k,out⟩ ⟨y,b⟩,a⟩
  choose p hit e using req
  have ip : Injective p := by
    intro i j a; have l := e i; rw [a] at l; exact Nat.succ.inj (inj (l.injective (e j)).1)
  exact Set.infinite_range_of_injective ip ((moved_finite f).subset (Set.range_subset_iff.mpr hit))

theorem no_root (Q : Declared.Order) (z : Obj) : ¬R4Logic.root rel Q z := by
  rintro ⟨_,_,_,_,_,_,_,_,n,a,_⟩; exact no_table n a

end R5KFairFamilies
