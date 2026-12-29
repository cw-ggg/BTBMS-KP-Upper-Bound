import R5KFairFamiliesCollect

/-! A bounded formula can distinguish only finitely many adjacent pairs
of indices. Keep an empty interval around the cut and halve it when
instantiating a bounded quantifier. Objects outside the towers are fixed individually. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairFamilies
open R5KFairCompile Function R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded

variable {s t : Set Obj} {a b c d : ℕ} {x y u v : Obj} {p : Formula}

inductive Match (s : Set Obj) (a b : ℕ) : Obj → Obj → Prop where
  | fixed {z} : z ∈ s → z ∉ ground → Match s a b z z
  | low (k i : ℕ) : i < a → Match s a b (tower k i) (tower k i)
  | high (k i : ℕ) : b ≤ i → Match s a b (tower k i) (tower k (i+1))

theorem Match.weaken (h : Match s a b x y) (e : s ⊆ t) (l : a ≤ c) (r : d ≤ b) :
    Match t c d x y := by
  cases h with
  | fixed i j => exact .fixed (e i) j
  | low k i j => exact .low _ _ (by omega)
  | high k i j => exact .high _ _ (by omega)

theorem no_tower {z : Obj} (h : z ∉ ground) (k i : ℕ) : tower k i ≠ z := fun e => h ⟨k,i,e⟩

theorem tower_mem (k i l j : ℕ) : member (tower k i) (tower l j) ↔
    (l = 0 ∧ k = 0 ∧ i < j) ∨ (l = k+1 ∧ i = j) := by
  cases l with
  | zero => cases k with
    | zero => simp [tower,num_mem,num_inj.eq_iff]
    | succ k =>
      have h : ¬member (tower (k+1) i) (num (j+1)) := by
        intro m; obtain ⟨n,_,e⟩ := (num_mem _ _).mp m; exact pos_ne_num _ _ _ e.symm
      simp only [show tower 0 j = num (j+1) from rfl,h]
      simp
  | succ l =>
    rw [show tower (l+1) j = one (tower l j) from rfl,one_mem,tower_eq]
    simp [eq_comm]

theorem out_mem {z : Obj} (h : z ∉ ground) (k i : ℕ) :
    member z (tower k i) ↔ k = 0 ∧ z = num 0 := by
  cases k with
  | zero =>
    rw [tower,num_mem]
    constructor
    · rintro ⟨j,_,rfl⟩
      cases j with
      | zero => exact ⟨rfl,rfl⟩
      | succ j => exact (h (tower_ground 0 j)).elim
    rintro ⟨_,rfl⟩; exact ⟨0,by omega,rfl⟩
  | succ k => rw [tower,one_mem]; simp [(no_tower h k i).symm]

theorem Match.eq (h : Match s a b x y) (j : Match s a b u v) (le : a ≤ b) : x = u ↔ y = v := by
  cases h <;> cases j <;> try rfl
  all_goals first
    | simp only [tower_eq]; omega
    | exact iff_of_false (no_tower (by assumption) _ _) (no_tower (by assumption) _ _)
    | exact iff_of_false (Ne.symm (no_tower (by assumption) _ _)) (Ne.symm (no_tower (by assumption) _ _))

theorem bound_indices (f : s.Finite) : ∃ n, ∀ k i, tower k i ∈ s → i < n := by
  have t : (⋃ x ∈ s, {i | ∃ k, tower k i = x}).Finite := by
    apply f.biUnion
    intro x _; apply Set.Subsingleton.finite
    rintro i ⟨k,rfl⟩ j ⟨l,e⟩; exact (tower_eq.mp e).2.symm
  obtain ⟨k,h⟩ := t.bddAbove
  exact ⟨k+1,fun l i m => Nat.lt_succ_of_le (h (Set.mem_biUnion m ⟨l,rfl⟩))⟩

def Tail (s : Set Obj) (n : ℕ) := ∀ y ∈ s, ∀ k j, n ≤ j → (member (tower k j) y ↔ member (tower k (j+1)) y)

theorem tail_exists (f : s.Finite) : ∃ n, Tail s n := by
  let u := ⋃ y ∈ s, (↑(row y).2 : Set Obj)
  have fin : u.Finite := f.biUnion (fun _ _ => Finset.finite_toSet _)
  obtain ⟨n,bnd⟩ := bound_indices fin
  have out (y) (m : y ∈ s) (k j : ℕ) (l : n ≤ j) : tower k j ∉ (row y).2 :=
    fun h => l.not_gt (bnd k j (Set.mem_biUnion m h))
  refine ⟨n,fun y m k j l => ?_⟩
  simp [member,out y m k j l,out y m k (j+1) (by omega)]

theorem Match.mem (h : Match s a b x y) (j : Match s a b u v) (le : a ≤ b)
    (tail : Tail s a) : member x u ↔ member y v := by
  cases h <;> cases j <;> try rfl
  all_goals first
    | rw [tower_mem,tower_mem]; omega
    | exact tail _ (by assumption) _ _ (by omega)
    | rw [out_mem (by assumption),out_mem (by assumption)]

def widen (s : Set Obj) := s ∪ insert (num 0) (⋃ z ∈ s, col z \ ground)

theorem widen_fin (h : s.Finite) : (widen s).Finite :=
  h.union ((h.biUnion (fun z _ => off z)).insert _)

theorem Match.outside (h : Match s a b x y) (m : member u x ∨ member u y) (out : u ∉ ground) :
    u ∈ widen s := by
  cases h with
  | fixed i _ => exact .inr (.inr (Set.mem_biUnion i ⟨or_self_iff.mp m,out⟩))
  | low | high =>
    simp only [out_mem out,or_self_iff] at m
    exact .inr (.inl m.2)

theorem Match.forth {n : ℕ} (h : Match s a b x y) (m : member u x) (gap : a+2*n+1 ≤ b) :
    ∃ c d v, a ≤ c ∧ d ≤ b ∧ c+n ≤ d ∧ Match (widen s) c d u v := by
  by_cases z : u ∈ ground
  · obtain ⟨k,i,rfl⟩ := z
    by_cases l : i < a+n
    · exact ⟨a+n,b,_,by omega,le_rfl,by omega,.low _ _ l⟩
    exact ⟨a,a+n,_,le_rfl,by omega,le_rfl,.high _ _ (by omega)⟩
  exact ⟨a,b,_,le_rfl,le_rfl,by omega,.fixed (h.outside (.inl m) z) z⟩

theorem Match.back {n : ℕ} (h : Match s a b x y) (m : member v y) (gap : a+2*n+1 ≤ b) :
    ∃ c d u, a ≤ c ∧ d ≤ b ∧ c+n ≤ d ∧ Match (widen s) c d u v := by
  by_cases z : v ∈ ground
  · obtain ⟨k,i,rfl⟩ := z
    by_cases l : i < a+n+1
    · exact ⟨a+n+1,b,_,by omega,le_rfl,by omega,.low _ _ l⟩
    cases i with
    | zero => omega
    | succ i => exact ⟨a,a+n,_,le_rfl,by omega,le_rfl,.high _ _ (by omega)⟩
  exact ⟨a,b,_,le_rfl,le_rfl,by omega,.fixed (h.outside (.inr m) z) z⟩

def Agree (s : Set Obj) (a b : ℕ) (σ τ : ℕ → Obj) (p : Formula) :=
  ∀ i, p.free false i → Match s a b (σ i) (τ i)

theorem bounded_match (m : Matrix true p) (f : s.Finite) :
    ∃ n, ∀ a b, n ≤ a → a+n ≤ b → ∀ σ τ, Agree s a b σ τ p → (Sat σ p ↔ Sat τ p) := by
  induction m generalizing s with
  | eq i j =>
    exact ⟨0,fun _ _ _ l _ _ h => (h i ⟨rfl,.inl rfl⟩).eq (h j ⟨rfl,.inr rfl⟩) l⟩
  | mem i j =>
    obtain ⟨n,r⟩ := tail_exists f
    exact ⟨n,fun _ _ t l _ _ h => (h i ⟨rfl,.inl rfl⟩).mem (h j ⟨rfl,.inr rfl⟩)
      (by omega) (fun y g i j d => r y g i j (t.trans d))⟩
  | neg _ ih =>
    obtain ⟨n,t⟩ := ih f
    exact ⟨n,fun a b r l σ τ h => not_congr (t a b r l σ τ h)⟩
  | both _ _ ih jh =>
    obtain ⟨n,t⟩ := ih f
    obtain ⟨k,r⟩ := jh f
    refine ⟨max n k,fun a b i j σ τ h => and_congr ?_ ?_⟩
    · exact t a b (by omega) (by omega) σ τ (fun u m => h u (.inl m))
    exact r a b (by omega) (by omega) σ τ (fun u m => h u (.inr m))
  | exists' _ e => cases e
  | @bd p i j ne _ ih =>
    obtain ⟨n,t⟩ := ih (widen_fin f)
    obtain ⟨k,r⟩ := tail_exists (widen_fin f)
    refine ⟨max k (2*n+1),?_⟩
    intro a b lo hi σ τ h
    have u := h j ⟨fun _ => ne.symm,.inl ⟨rfl,.inr rfl⟩⟩
    have step {c d x y} (l : a ≤ c) (g : d ≤ b) (z : c+n ≤ d)
        (q : Match (widen s) c d x y) :
        (member x (σ j) ∧ Sat (update σ i x) p) ↔ (member y (τ j) ∧ Sat (update τ i y) p) := by
      have sub : s ⊆ widen s := Set.subset_union_left
      refine and_congr (q.mem (u.weaken sub l g) (by omega)
        (fun z e i j m => r z e i j (by omega))) (t c d (by omega) z _ _ ?_)
      intro v e
      by_cases b : v = i
      · subst v; rw [update_self,update_self]; exact q
      rw [update_of_ne b,update_of_ne b]
      exact (h v ⟨fun _ => b,.inr e⟩).weaken sub l g
    simp only [Sat,bounded,Formula.Real,bel,update_self,update_of_ne ne.symm]
    constructor
    · rintro ⟨x,m,p⟩
      obtain ⟨c,d,y,l,g,z,q⟩ := u.forth (n := n) m (by omega)
      exact ⟨y,(step l g z q).mp ⟨m,p⟩⟩
    rintro ⟨y,m,p⟩
    obtain ⟨c,d,x,l,g,z,q⟩ := u.back (n := n) m (by omega)
    exact ⟨x,(step l g z q).mpr ⟨m,p⟩⟩

theorem stabilizes (m : Matrix true p) (σ : ℕ → Obj) :
    ∃ n, ∀ k j, n ≤ j → (Sat (update σ 0 (tower k j)) p ↔ Sat (update σ 0 (tower k n)) p) := by
  let s := σ '' {i | i < p.bound}
  have fin : s.Finite := (Set.finite_lt_nat p.bound).image _
  obtain ⟨n,t⟩ := bounded_match m fin
  obtain ⟨k,h⟩ := bound_indices fin
  let a := max n (k+1)
  refine ⟨a+n,?_⟩
  intro r j l
  induction j,l using Nat.le_induction with
  | base => rfl
  | succ j l ih =>
    refine Iff.trans (Iff.symm (t a j (le_max_left ..) l _ _ ?_)) ih
    intro i e
    by_cases b : i = 0
    · subst i; rw [update_self,update_self]; exact .high _ _ le_rfl
    rw [update_of_ne b,update_of_ne b]
    have u : σ i ∈ s := ⟨i,Formula.free_lt e,rfl⟩
    by_cases d : σ i ∈ ground
    · obtain ⟨l,q,z⟩ := d
      rw [← z] at u ⊢
      exact .low _ _ ((h l q u).trans_le (by unfold a; omega))
    exact .fixed u d

def selected (σ : ℕ → Obj) (p : Formula) : Set Obj :=
  {x | member x (σ 1) ∧ Sat (update σ 0 x) p}

theorem tame_selected (m : Matrix true p) (σ : ℕ → Obj) : Tame (selected σ p) := by
  obtain ⟨n,t⟩ := stabilizes m σ
  let g (x : Obj) := {y | y = x ∧ Sat (update σ 0 y) p}
  have e : selected σ p = ⋃ x ∈ col (σ 1), g x := by ext; simp [g,col,selected]
  rw [e]
  apply decompose (columns _) (fun x _ => finite_tame ((Set.finite_singleton x).subset (fun _ h => h.1)))
  intro k f
  let r := (Set.finite_lt_nat n).image (tower k)
  by_cases h : Sat (update σ 0 (tower k n)) p
  · refine ⟨{k},?_⟩; rw [layer_one]
    constructor
    · apply Set.finite_empty.subset
      rintro y ⟨z,u⟩
      obtain ⟨x,⟨_,l⟩,rfl,_⟩ := Set.mem_iUnion₂.mp z
      exact (u l).elim
    apply (f.union r).subset
    rintro _ ⟨⟨i,rfl⟩,d⟩
    rcases lt_or_ge i n with lt|le
    · exact .inr ⟨i,lt,rfl⟩
    exact .inl ⟨⟨i,rfl⟩,fun a => d (Set.mem_biUnion ⟨a,⟨i,rfl⟩⟩ ⟨rfl,(t k i le).mpr h⟩)⟩
  apply finite_tame
  apply r.subset
  intro y z
  obtain ⟨_,⟨_,⟨i,rfl⟩⟩,rfl,b⟩ := Set.mem_iUnion₂.mp z
  exact ⟨i,lt_of_not_ge (fun l => h ((t k i l).mp b)),rfl⟩

variable {w : World} {o : OrderD} {ρ : Valuation} {k L : ℕ} {τ : ℕ → Obj}

theorem trace_sep (a : Ready w τ) (m : Matrix true p) (fresh : ¬p.free false 2) :
    ¬Trace body o ρ L k w (tr τ true (.ex 2 (Source.sep p))) := by
  apply exists_plain a (Source.sep_small m)
  obtain ⟨z,h,t⟩ := represent (tame_selected m τ) (fun _ g => down (a 1) g.1)
  refine ⟨z,h,?_⟩
  simp (disch := decide) only [Sat,Source.sep,Formula.Real,every_real,Formula.real_imp,
    bel,update_self,update_of_ne,update_comm (show (2 : ℕ) ≠ 0 by decide),Formula.real_update fresh]
  exact ⟨fun x => (t x).mp,fun x b e => (t x).mpr ⟨b,e⟩⟩

theorem trace_rest (a : Ready w τ) : ¬Trace body o ρ L k w (tr τ true Names.takeRest) :=
  trace_sep a (.neg (.eq _ _)) Names.fresh

end R5KFairFamilies
