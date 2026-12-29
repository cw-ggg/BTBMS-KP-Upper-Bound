import R5KFairFamiliesModel

/-! Closure of the actual columns and bounds on the graphs they contain. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairFamilies
open R5KFairCompile Function R5KLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic

def Tame (s : Set Obj) := ∃ l : Finset ℕ, (s \ lanes l).Finite ∧ (lanes l \ s).Finite

variable {w : World} {s t : Set Obj}

theorem finite_tame (h : s.Finite) : Tame s := ⟨∅,h.sdiff,by simp⟩

theorem boundary (x : Obj) : (col x \ lanes (row x).1).Finite ∧ (lanes (row x).1 \ col x).Finite := by
  have fin := (row x).2.finite_toSet
  refine ⟨fin.subset (fun _ h => h.1.mpr h.2),fin.subset ?_⟩
  intro y h
  by_contra no
  exact h.2 ⟨fun m => (no m).elim,fun p => (p h.1).elim⟩

theorem columns (x : Obj) : Tame (col x) := ⟨_,boundary x⟩

theorem off (x : Obj) : (col x \ ground).Finite :=
  (boundary x).1.subset fun _ m => ⟨m.1,fun j => m.2 (lanes_sub _ j)⟩

theorem represent (tame : Tame s) (ready : ∀ x ∈ s, Avail w x) :
    ∃ y, Avail w y ∧ ∀ x, member x y ↔ x ∈ s := by
  obtain ⟨l,h,g⟩ := tame
  let f := h.union g
  refine ⟨code (l,f.toFinset),?_,fun x => ?_⟩
  · intro i m
    have j : i ∈ letters _ := List.mem_toFinset.mpr m
    rw [← support,row_code,names,Finset.mem_biUnion] at j
    obtain ⟨x,k,t⟩ := j
    have ax : Avail w x := by
      rcases f.mem_toFinset.mp k with r|⟨⟨n,_,q,rfl⟩,_⟩
      · exact ready _ r.1
      exact tower_avail _ _ _
    exact ax i (List.mem_toFinset.mp t)
  simp only [member,row_code,Set.Finite.mem_toFinset,Set.mem_union,Set.mem_sdiff]; tauto

theorem pairing {x y : Obj} (a : Avail w x) (b : Avail w y) :
    ∃ z, Avail w z ∧ Graph.Double rel z x y := by
  obtain ⟨z,c,h⟩ := represent (w := w) (finite_tame (Set.Finite.insert x (Set.finite_singleton y)))
    (fun _ m => by rcases m with rfl|rfl <;> assumption)
  exact ⟨z,c,h⟩

def join (a : Obj) : Set Obj := {x | ∃ y, member y a ∧ member x y}

theorem Tame.union (a : Tame s) (b : Tame t) : Tame (s ∪ t) := by
  obtain ⟨l,u,v⟩ := a
  obtain ⟨k,d,e⟩ := b
  have eq : lanes (l ∪ k) = lanes l ∪ lanes k := by
    ext; simp [lanes,or_and_right,exists_or]
  refine ⟨l ∪ k,?_⟩; rw [eq]
  constructor
  · apply (u.union d).subset
    intro x; simp only [Set.mem_union,Set.mem_sdiff]; tauto
  apply (v.union e).subset
  intro x; simp only [Set.mem_union,Set.mem_sdiff]; tauto

theorem tame_union {α : Type} {u : Set α} (f : u.Finite) {g : α → Set Obj}
    (h : ∀ i ∈ u, Tame (g i)) : Tame (⋃ i ∈ u, g i) := by
  induction u,f using Set.Finite.induction_on with
  | empty => simp; exact finite_tame Set.finite_empty
  | @insert x u _ _ ih =>
    rw [Set.biUnion_insert]
    exact (h x (Set.mem_insert x _)).union (ih (fun i m => h i (Set.mem_insert_of_mem _ m)))

theorem layer_one (k : ℕ) : lanes {k} = layer k := by ext; simp [lanes]

theorem restrict_lane {k : ℕ} (h : (layer k \ s).Finite) : Tame (s ∩ layer k) := by
  refine ⟨{k},?_⟩; rw [layer_one]
  exact ⟨Set.finite_empty.subset (fun _ m => (m.2 m.1.2).elim),
    h.subset fun _ m => ⟨m.1, fun g => m.2 ⟨g,m.1⟩⟩⟩

theorem decompose {g : Obj → Set Obj} (t : Tame s) (f : ∀ x ∈ s, Tame (g x))
    (a : ∀ k, (layer k \ s).Finite → Tame (⋃ x ∈ s ∩ layer k, g x)) : Tame (⋃ x ∈ s, g x) := by
  obtain ⟨l,u,v⟩ := t
  have e : (⋃ x ∈ s, g x) = (⋃ x ∈ s \ lanes l, g x) ∪
      ⋃ k ∈ (↑l : Set ℕ), ⋃ x ∈ s ∩ layer k, g x := by
    ext x
    simp only [Set.mem_iUnion,Set.mem_union,Set.mem_inter_iff,Set.mem_sdiff,lanes,
      Set.mem_ofPred_eq,Finset.mem_coe]
    grind
  rw [e]
  exact (tame_union u (fun _ m => f _ m.1)).union (tame_union l.finite_toSet
    (fun k m => a k (v.subset fun _ j => ⟨⟨k,m,j.1⟩,j.2⟩)))

theorem single_image (t : Tame s) : Tame (one '' s) := by
  rw [Set.image_eq_iUnion]
  apply decompose t (fun _ _ => finite_tame (Set.finite_singleton _))
  intro k fin
  refine ⟨{k+1},?_⟩; rw [layer_one]
  constructor
  · apply Set.finite_empty.subset
    rintro x ⟨h,u⟩
    obtain ⟨_,⟨_,⟨i,rfl⟩⟩,rfl⟩ := Set.mem_iUnion₂.mp h
    exact (u ⟨i,rfl⟩).elim
  apply (fin.image one).subset
  rintro _ ⟨⟨i,rfl⟩,u⟩
  exact ⟨_,⟨⟨i,rfl⟩,fun m => u (Set.mem_biUnion ⟨m,⟨i,rfl⟩⟩ rfl)⟩,rfl⟩

theorem single_family {a : Obj} (h : Avail w a) :
    ∃ z, Avail w z ∧ ∀ y, member y z ↔ ∃ x, member x a ∧ one x = y := by
  apply represent (single_image (columns a))
  rintro _ ⟨x,m,rfl⟩; exact one_avail (down h m)

theorem tame_join (a : Obj) : Tame (join a) := by
  have e : join a = ⋃ x ∈ col a, col x := by ext; simp [join,col]
  rw [e]
  apply decompose (columns a) (fun x _ => columns x)
  intro k fin
  cases k with
  | zero =>
    have t : (⋃ x ∈ col a ∩ layer 0, col x) = col (atom 0) := by
      ext x; constructor
      · intro m
        obtain ⟨_,⟨_,⟨i,rfl⟩⟩,r⟩ := Set.mem_iUnion₂.mp m
        obtain ⟨j,_,e⟩ := (num_mem _ (i+1)).mp r; exact (omega_iff _).mpr ⟨j,e⟩
      intro m
      obtain ⟨i,rfl⟩ := (omega_iff _).mp m
      obtain ⟨k,bnd⟩ := (fin.preimage (tower_inj 0).injOn).bddAbove
      let j := k+i+1
      have r : tower 0 j ∈ col a := by
        by_contra no
        have := bnd (show j ∈ tower 0 ⁻¹' (layer 0 \ col a) from ⟨⟨_,rfl⟩,no⟩)
        unfold j at this; omega
      exact Set.mem_biUnion ⟨r,⟨_,rfl⟩⟩ ((num_mem _ (j+1)).mpr ⟨i,by unfold j; omega,rfl⟩)
    rw [t]; exact columns _
  | succ k =>
    refine ⟨{k},?_⟩; rw [layer_one]
    constructor
    · apply Set.finite_empty.subset
      rintro x ⟨h,u⟩
      obtain ⟨_,⟨_,⟨i,rfl⟩⟩,m⟩ := Set.mem_iUnion₂.mp h
      exact (u ⟨i,((one_mem _ _).mp m).symm⟩).elim
    apply (fin.preimage one_inj.injOn).subset
    rintro _ ⟨⟨i,rfl⟩,u⟩
    exact ⟨⟨i,rfl⟩,fun m => u (Set.mem_biUnion ⟨m,⟨i,rfl⟩⟩ ((one_mem _ _).mpr rfl))⟩

theorem unionSet {a : Obj} (h : Avail w a) :
    ∃ z, Avail w z ∧ ∀ t, member t z ↔ ∃ x, member x a ∧ member t x :=
  represent (tame_join a) (fun _ ⟨_,m,p⟩ => down (down h m) p)

end R5KFairFamilies
