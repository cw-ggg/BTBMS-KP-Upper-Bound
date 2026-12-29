import R5KFairAxiomsModel

/-! Closure of the actual columns and bounds on the graphs they contain. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairAxioms
open R5KFairCompile Function R5KLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic

structure Tame (s : Set Obj) : Prop where
  off : (s \ W).Finite
  cases : s.Finite ∨ (W \ s).Finite

variable {w : World} {s t : Set Obj}

theorem finite_tame (h : s.Finite) : Tame s := ⟨h.sdiff,.inl h⟩

theorem columns (x : Obj) : Tame (col x) := by
  have fin := (row x).2.finite_toSet
  constructor
  · exact fin.subset fun _ h => h.1.mpr fun a => h.2 a.2
  by_cases h : (row x).1 = true
  · right
    apply fin.subset
    intro y hy
    by_contra no
    exact hy.2 ⟨fun m => (no m).elim,fun p => (p ⟨h,hy.1⟩).elim⟩
  exact .inl (fin.subset fun _ m => m.mpr fun a => h a.1)

theorem represent (tame : Tame s) (ready : ∀ x ∈ s, Avail w x) :
    ∃ y, Avail w y ∧ ∀ x, member x y ↔ x ∈ s := by
  have buildSet (b : Bool) (e : Set Obj) (f : e.Finite) (sub : e ⊆ s ∪ W)
      (d : ∀ x, (x ∈ e ↔ ¬(b = true ∧ x ∈ W)) ↔ x ∈ s) :
      ∃ y, Avail w y ∧ ∀ x, member x y ↔ x ∈ s := by
    refine ⟨code (b,f.toFinset),?_,fun x => ?_⟩
    · intro i m
      have j : i ∈ letters _ := List.mem_toFinset.mpr m
      rw [← support,row_code,names,Finset.mem_biUnion] at j
      obtain ⟨x,k,t⟩ := j
      have ax : Avail w x := by
        rcases sub (f.mem_toFinset.mp k) with r|⟨n,rfl⟩
        · exact ready _ r
        exact num_avail w n
      exact ax i (List.mem_toFinset.mp t)
    simpa only [member,row_code,Set.Finite.mem_toFinset] using d x
  rcases tame.cases with h|h
  · exact buildSet false s h Set.subset_union_left (by simp)
  apply buildSet true _ (tame.off.union h)
  · exact fun _ m => m.imp And.left And.left
  intro x; simp only [Set.mem_union,Set.mem_sdiff,true_and]; tauto

theorem pairing {x y : Obj} (a : Avail w x) (b : Avail w y) :
    ∃ z, Avail w z ∧ Graph.Double rel z x y := by
  obtain ⟨z,c,h⟩ := represent (w := w) (finite_tame (Set.Finite.insert x (Set.finite_singleton y)))
    (fun _ m => by rcases m with rfl|rfl <;> assumption)
  exact ⟨z,c,h⟩

def join (a : Obj) : Set Obj := {x | ∃ y, member y a ∧ member x y}

theorem tame_join (a : Obj) : Tame (join a) := by
  constructor
  · apply ((columns a).off.biUnion (t := fun y => col y \ W) (fun y _ => (columns y).off)).subset
    rintro x ⟨⟨y,m,p⟩,h⟩
    have out : y ∉ W := by
      rintro ⟨n,rfl⟩
      obtain ⟨i,_,e⟩ := (num_mem _ _).mp p; exact h ⟨_,e⟩
    exact Set.mem_biUnion ⟨m,out⟩ ⟨p,h⟩
  rcases (columns a).cases with f|f
  · by_cases h : ∀ y ∈ col a, (col y).Finite
    · left
      exact (f.biUnion h).subset (fun _ ⟨y,m,p⟩ => Set.mem_biUnion m p)
    push Not at h
    obtain ⟨y,m,t⟩ := h
    right
    exact ((columns y).cases.resolve_left t).subset fun _ p => ⟨p.1,fun k => p.2 ⟨y,m,k⟩⟩
  right
  apply Set.finite_empty.subset
  rintro _ ⟨⟨i,rfl⟩,h⟩
  obtain ⟨_,⟨j,rfl⟩,out⟩ := infinite_W.exists_notMem_finite
    (f.union (digits (i+1)).finite_toSet)
  have jmem : member (num j) a := by
    by_contra no; exact out (.inl ⟨⟨_,rfl⟩,no⟩)
  have lt : i < j := by
    by_contra! l; exact out (.inr ((digit _ _).mpr ⟨j,by omega,rfl⟩))
  exact (h ⟨_,jmem,(num_mem _ _).mpr ⟨i,lt,rfl⟩⟩).elim

theorem unionSet {a : Obj} (h : Avail w a) :
    ∃ z, Avail w z ∧ ∀ t, member t z ↔ ∃ x, member x a ∧ member t x :=
  represent (tame_join a) (fun _ ⟨_,m,p⟩ => down (down h m) p)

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

theorem no_domain {u f : Obj} (n : NumberSet rel u) : ¬Graph.OnDomain rel f u := by
  intro h
  obtain ⟨x,_,m,inj⟩ := R5KLowerGap.Names.numerals n
  have one (i : ℕ) : ∃ p, member p f ∧ ∃ y, Graph.Pair rel p (x i) y := by
    obtain ⟨y,⟨p,k,g⟩,_⟩ := h.2 _ (m i); exact ⟨p,k,y,g⟩
  choose p hit y e using one
  have ip : Injective p := by
    intro i j a; have l := e i; rw [a] at l; exact inj (l.injective (e j)).1
  apply Set.infinite_range_of_injective ip
  apply (columns f).off.subset
  rintro _ ⟨i,rfl⟩; exact ⟨hit i,pair_off (e i)⟩

theorem no_test (f : Obj) : ¬Graph.Surj rel f (atom 0) (atom 1) :=
  fun h => no_domain numbers h.1

theorem no_root (Q : Declared.Order) (z : Obj) : ¬R4Logic.root rel Q z := by
  rintro ⟨_,_,_,_,_,_,_,_,n,_,_,g,_⟩; exact no_domain n g

end R5KFairAxioms
