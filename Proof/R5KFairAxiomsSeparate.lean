import R5KFairAxiomsCollect

/-! A bounded formula can distinguish only finitely many adjacent pairs
of numerals. Keep an empty interval around the cut and halve it when
instantiating a bounded quantifier. Non-numerals are fixed individually. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairAxioms
open R5KFairCompile Function R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded

variable {s t : Set Obj} {a b c d : ℕ} {x y u v : Obj} {p : Formula}

inductive Match (s : Set Obj) (a b : ℕ) : Obj → Obj → Prop where
  | fixed {z} : z ∈ s → z ∉ W → Match s a b z z
  | low (i : ℕ) : i < a → Match s a b (num i) (num i)
  | high (i : ℕ) : b ≤ i → Match s a b (num i) (num (i+1))

theorem Match.weaken (h : Match s a b x y) (e : s ⊆ t) (l : a ≤ c) (r : d ≤ b) :
    Match t c d x y := by
  cases h with
  | fixed i j => exact .fixed (e i) j
  | low i j => exact .low _ (by omega)
  | high i j => exact .high _ (by omega)

theorem no_num {z : Obj} (h : z ∉ W) (i : ℕ) : num i ≠ z := fun e => h ⟨i,e⟩

theorem num_lt (i j : ℕ) : member (num i) (num j) ↔ i < j := by
  simp [num_mem,num_inj.eq_iff]

theorem not_num_mem {z : Obj} (h : z ∉ W) (i : ℕ) : ¬member z (num i) := by
  intro m; obtain ⟨_,_,e⟩ := (num_mem _ _).mp m; exact h ⟨_,e⟩

theorem Match.eq (h : Match s a b x y) (j : Match s a b u v) (le : a ≤ b) : x = u ↔ y = v := by
  cases h <;> cases j <;> try rfl
  all_goals first
    | simp only [num_inj.eq_iff]; omega
    | exact iff_of_false (no_num (by assumption) _) (no_num (by assumption) _)
    | exact iff_of_false (Ne.symm (no_num (by assumption) _)) (Ne.symm (no_num (by assumption) _))

def Tail (s : Set Obj) (n : ℕ) := ∀ y ∈ s, ∀ j ≥ n, member (num j) y ↔ member (num (j+1)) y

theorem tail_exists (f : s.Finite) : ∃ n, Tail s n := by
  let u := ⋃ y ∈ s, (↑(row y).2 : Set Obj)
  have fin : u.Finite := f.biUnion (fun _ _ => Finset.finite_toSet _)
  obtain ⟨k,bnd⟩ := (fin.preimage num_inj.injOn).bddAbove
  have out (y) (m : y ∈ s) (j : ℕ) (l : k < j) : num j ∉ (row y).2 :=
    fun h => l.not_ge (bnd (show j ∈ num ⁻¹' u from Set.mem_biUnion m h))
  refine ⟨k+1,fun y m j l => ?_⟩
  have mem (i : ℕ) : num i ∈ W := ⟨_,rfl⟩
  simp [member,out y m j l,out y m (j+1) (by omega),mem]

theorem Match.mem (h : Match s a b x y) (j : Match s a b u v) (le : a ≤ b)
    (tail : Tail s a) : member x u ↔ member y v := by
  cases h <;> cases j <;> try rfl
  all_goals first
    | rw [num_lt,num_lt]; omega
    | exact tail _ (by assumption) _ (by omega)
    | exact iff_of_false (not_num_mem (by assumption) _) (not_num_mem (by assumption) _)

def widen (s : Set Obj) := s ∪ ⋃ z ∈ s, col z \ W

theorem widen_fin (h : s.Finite) : (widen s).Finite :=
  h.union (h.biUnion (fun z _ => (columns z).off))

theorem Match.outside (h : Match s a b x y) (m : member u x ∨ member u y) (out : u ∉ W) :
    u ∈ widen s := by
  cases h with
  | fixed i _ => exact .inr (Set.mem_biUnion i ⟨or_self_iff.mp m,out⟩)
  | low | high => exact (m.elim (not_num_mem out _) (not_num_mem out _)).elim

theorem Match.forth {n : ℕ} (h : Match s a b x y) (m : member u x) (gap : a+2*n+1 ≤ b) :
    ∃ c d v, a ≤ c ∧ d ≤ b ∧ c+n ≤ d ∧ Match (widen s) c d u v := by
  by_cases z : u ∈ W
  · obtain ⟨i,rfl⟩ := z
    by_cases l : i < a+n
    · exact ⟨a+n,b,_,by omega,le_rfl,by omega,.low _ l⟩
    exact ⟨a,a+n,_,le_rfl,by omega,le_rfl,.high _ (by omega)⟩
  exact ⟨a,b,_,le_rfl,le_rfl,by omega,.fixed (h.outside (.inl m) z) z⟩

theorem Match.back {n : ℕ} (h : Match s a b x y) (m : member v y) (gap : a+2*n+1 ≤ b) :
    ∃ c d u, a ≤ c ∧ d ≤ b ∧ c+n ≤ d ∧ Match (widen s) c d u v := by
  by_cases z : v ∈ W
  · obtain ⟨i,rfl⟩ := z
    by_cases l : i < a+n+1
    · exact ⟨a+n+1,b,_,by omega,le_rfl,by omega,.low _ l⟩
    cases i with
    | zero => omega
    | succ i => exact ⟨a,a+n,_,le_rfl,by omega,le_rfl,.high _ (by omega)⟩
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
      (by omega) (fun y g i d => r y g i (t.trans d))⟩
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
        (fun z e i m => r z e i (by omega))) (t c d (by omega) z _ _ ?_)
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
    ∃ n, ∀ j ≥ n, Sat (update σ 0 (num j)) p ↔ Sat (update σ 0 (num n)) p := by
  let s := σ '' {i | i < p.bound}
  have fin : s.Finite := (Set.finite_lt_nat p.bound).image _
  obtain ⟨n,t⟩ := bounded_match m fin
  obtain ⟨k,h⟩ := (fin.preimage num_inj.injOn).bddAbove
  let a := max n (k+1)
  refine ⟨a+n,?_⟩
  intro j l
  induction j,l using Nat.le_induction with
  | base => rfl
  | succ j l ih =>
    refine Iff.trans (Iff.symm (t a j (le_max_left ..) l _ _ ?_)) ih
    intro i e
    by_cases b : i = 0
    · subst i; rw [update_self,update_self]; exact .high _ le_rfl
    rw [update_of_ne b,update_of_ne b]
    have u : σ i ∈ s := ⟨i,Formula.free_lt e,rfl⟩
    by_cases d : σ i ∈ W
    · obtain ⟨q,z⟩ := d
      rw [← z] at u ⊢
      exact .low _ ((Nat.lt_succ_of_le (h (show q ∈ num ⁻¹' s from u))).trans_le (le_max_right ..))
    exact .fixed u d

def selected (σ : ℕ → Obj) (p : Formula) : Set Obj :=
  {x | member x (σ 1) ∧ Sat (update σ 0 x) p}

theorem tame_selected (m : Matrix true p) (σ : ℕ → Obj) : Tame (selected σ p) := by
  have old := columns (σ 1)
  have sub : selected σ p ⊆ col (σ 1) := fun _ h => h.1
  refine ⟨old.off.subset (fun _ h => ⟨sub h.1,h.2⟩),?_⟩
  rcases old.cases with h|h
  · exact .inl (h.subset sub)
  obtain ⟨n,t⟩ := stabilizes m σ
  by_cases e : Sat (update σ 0 (num n)) p
  · right
    apply (h.union (digits n).finite_toSet).subset
    rintro _ ⟨⟨j,rfl⟩,u⟩
    rcases lt_or_ge j n with lt|le
    · exact .inr ((digit _ _).mpr ⟨j,lt,rfl⟩)
    exact .inl ⟨⟨_,rfl⟩,fun k => u ⟨k,(t _ le).mpr e⟩⟩
  left
  apply (old.off.union (digits n).finite_toSet).subset
  intro x r
  by_cases g : x ∈ W
  · obtain ⟨j,rfl⟩ := g
    exact .inr ((digit _ _).mpr ⟨j,lt_of_not_ge (fun l => e ((t _ l).mp r.2)),rfl⟩)
  exact .inl ⟨sub r,g⟩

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

end R5KFairAxioms
