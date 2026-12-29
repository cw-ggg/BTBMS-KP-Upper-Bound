import R5KFairParametersTrace

/-! Each bounded quantifier exposes finitely many additional templates.
Indices in different templates share one gap. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairParameters
open R5KFairCompile Function R5KLogic R5KLowerGap
open R5KFairFamilies (Ready)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded

abbrev Tpl := Obj ⊕ Lane

def val : Tpl → ℕ → Obj
  | .inl t, _ => t
  | .inr p, i => tower p i

def Line (a b i j : ℕ) := i = j ∧ i < a ∨ j = i+1 ∧ b ≤ i

def Respects (r : ℕ → ℕ → Prop) (n : ℕ) := ∀ a b i j u v, n ≤ a → a ≤ b →
  Line a b i j → Line a b u v → (r i u ↔ r j v)

theorem respect_left {P : ℕ → Prop} {Q : Prop} (h : Tail (fun i => P i ↔ Q)) :
    Tail (Respects (fun i _ => P i)) := by
  obtain ⟨n,r⟩ := h
  refine ⟨n,?_⟩
  rintro k l a b i j u v m e (⟨rfl,_⟩|⟨rfl,_⟩) _
  · rfl
  exact (r i (by omega)).trans (r _ (by omega)).symm

theorem flip {r s : ℕ → ℕ → Prop} (h : Tail (Respects r)) (e : ∀ i j, s i j ↔ r j i) :
    Tail (Respects s) := by
  apply h.mono
  intro n t a b i j u v l g x y
  exact (e i u).trans ((t a b _ _ _ _ l g y x).trans (e _ _).symm)

theorem respect_const (p : Lane) (x : Obj) : Tail (Respects fun i _ => tower p i = x) :=
  respect_left ((avoid p (Set.finite_singleton x)).mono (fun _ m => iff_false_intro m))

theorem respect_eq (p q : Tpl) : Tail (Respects fun i j => val p i = val q j) := by
  cases p with
  | inl x =>
    cases q with
    | inl => exact ⟨0,fun _ _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl⟩
    | inr q => exact flip (respect_const q x) (fun _ _ => eq_comm)
  | inr p =>
    cases q with
    | inl x => exact respect_const p x
    | inr q =>
      obtain ⟨n,h⟩ := disjoint_tail p q
      obtain ⟨m,t⟩ := disjoint_tail q p
      refine ⟨max n m,?_⟩
      intro k l a b i j u v r s x y
      change tower p i = tower q u ↔ tower p j = tower q v
      by_cases e : p = q
      · subst q; simp only [(tower_inj p).eq_iff]; unfold Line at x y; omega
      have f (i u : ℕ) (g : b ≤ i ∨ b ≤ u) : tower p i ≠ tower q u := by
        intro d
        rcases g with g|g
        · exact e (h _ (by omega) _ d).1
        exact e (t _ (by omega) _ d.symm).1.symm
      unfold Line at x y
      by_cases w : i = j ∧ u = v
      · rw [w.1,w.2]
      exact iff_of_false (f _ _ (by omega)) (f _ _ (by omega))

theorem respect_num (p : Tpl) : Tail (Respects fun i j => member (val p i) (num j)) := by
  cases p with
  | inl x =>
    by_cases w : x ∈ W
    · obtain ⟨i,rfl⟩ := w
      refine ⟨i+1,?_⟩
      intro k l a b i j u v r s x y
      simp only [val,num_mem,num_inj.eq_iff]; simp; unfold Line at y; omega
    refine ⟨0,?_⟩
    intro k l a b i j u v r s x' y
    have g (n : ℕ) : ¬member x (num n) := by
      rw [num_mem]; rintro ⟨z,_,e⟩; exact w ⟨_,e⟩
    simp [val,g]
  | inr p =>
    cases p with
    | nil =>
      refine ⟨0,?_⟩
      intro k l a b i j u v r s x y
      simp [val,tower,num_mem,num_inj.eq_iff]; unfold Line at x y; omega
    | cons c p =>
      obtain ⟨n,h⟩ := disjoint_tail (c::p) []
      refine ⟨max n 3,?_⟩
      intro k l a b i j u v r s x y
      have g (i u : ℕ) (d : n ≤ i) : ¬member (tower (c::p) i) (num u) := by
        rw [num_mem]; rintro ⟨z,_,e⟩; cases (h i d z e.symm).1
      rcases x with ⟨rfl,_⟩|⟨rfl,_⟩
      · rcases y with ⟨rfl,_⟩|⟨rfl,_⟩
        · rfl
        simp only [val,num_mem]
        exact exists_congr (fun k => by have := @small_num k (tower p i) c; rw [tower]; grind)
      exact iff_of_false (g _ _ (by omega)) (g _ _ (by omega))

theorem respect_mem (p q : Tpl) : Tail (Respects fun i j => member (val p i) (val q j)) := by
  cases q with
  | inl y =>
    cases p with
    | inl => exact ⟨0,fun _ _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl⟩
    | inr p => exact respect_left (member_tail p y)
  | inr q =>
    cases q with
    | nil => exact respect_num p
    | cons c q =>
      cases c with
      | none => simpa only [val,tower,wrap_mem,reduceCtorEq,or_false] using respect_eq p (.inr q)
      | some x =>
        apply ((respect_eq p (.inr q)).and (respect_eq p (.inl x))).mono
        rintro n ⟨h,t⟩ a b i j u v l e r s
        simp only [val,tower,wrap_mem,Option.some.injEq]
        exact or_congr (h _ _ _ _ _ _ l e r s) (eq_comm.trans ((t _ _ _ _ _ _ l e r s).trans eq_comm))

variable {s t : Set Tpl} {a b c d : ℕ} {x y u v : Obj} {p : Formula}

def Match (s : Set Tpl) (a b : ℕ) (x y : Obj) :=
  ∃ q ∈ s, ∃ i j, Line a b i j ∧ x = val q i ∧ y = val q j

theorem Match.weaken (h : Match s a b x y) (e : s ⊆ t) (l : a ≤ c) (r : d ≤ b) :
    Match t c d x y := by
  obtain ⟨q,m,i,j,g,h,k⟩ := h
  exact ⟨q,e m,i,j,by unfold Line at *; omega,h,k⟩

theorem atomic_match (f : s.Finite) (R : Obj → Obj → Prop)
    (h : ∀ p q, Tail (Respects fun i j => R (val p i) (val q j))) :
    ∃ n, ∀ a b, n ≤ a → a ≤ b → ∀ {x y u v}, Match s a b x y → Match s a b u v → (R x u ↔ R y v) := by
  have e : Tail (fun n => ∀ p ∈ s, ∀ q ∈ s, Respects (fun i j => R (val p i) (val q j)) n) :=
    tail_all f fun p _ => tail_all f fun q _ => h p q
  obtain ⟨n,t⟩ := e
  refine ⟨n,?_⟩
  rintro a b g d _ _ _ _ ⟨p,i,x,y,l,rfl,rfl⟩ ⟨q,j,u,v,r,rfl,rfl⟩
  exact t a g p i q j _ _ _ _ _ _ le_rfl d l r

def children : Tpl → Set Tpl
  | .inl z => Sum.inl '' (↑(row z).2 : Set Obj) ∪ Sum.inr '' (↑(row z).1 : Set Lane)
  | .inr [] => {.inr []}
  | .inr (c::q) => insert (.inr q) (Sum.inl '' (↑c.toFinset : Set Obj))

def widen (s : Set Tpl) := s ∪ ⋃ z ∈ s, children z

theorem widen_fin (f : s.Finite) : (widen s).Finite := by
  apply f.union; apply f.biUnion
  rintro (z|_|⟨c,p⟩) _
  · exact ((row z).2.finite_toSet.image _).union ((row z).1.finite_toSet.image _)
  · exact Set.finite_singleton _
  exact (c.toFinset.finite_toSet.image _).insert _

theorem child {i : ℕ} {q : Tpl} (h : member x (val q i)) : ∃ t ∈ children q, ∃ j, x = val t j := by
  cases q with
  | inl z =>
    by_cases m : x ∈ lanes (row z).1
    · obtain ⟨p,g,j,rfl⟩ := m; exact ⟨_,.inr ⟨p,g,rfl⟩,j,rfl⟩
    exact ⟨_,.inl ⟨x,h.mpr m,rfl⟩,0,rfl⟩
  | inr p =>
    cases p with
    | nil =>
      obtain ⟨j,_,rfl⟩ := (num_mem x i).mp h
      exact ⟨.inr [],rfl,j,rfl⟩
    | cons c p =>
      rcases (wrap_mem _ _ _).mp h with rfl|e
      · exact ⟨.inr p,.inl rfl,i,rfl⟩
      exact ⟨_,.inr ⟨x,Option.mem_toFinset.mpr e,rfl⟩,0,rfl⟩

theorem Match.forth {n : ℕ} (h : Match s a b x y) (m : member u x) (gap : a+2*n+1 ≤ b) :
    ∃ c d v, a ≤ c ∧ d ≤ b ∧ c+n ≤ d ∧ Match (widen s) c d u v := by
  obtain ⟨q,t,_,_,_,rfl,rfl⟩ := h
  obtain ⟨p,r,i,rfl⟩ := child m
  have j : p ∈ widen s := .inr (Set.mem_biUnion t r)
  by_cases l : i < a+n
  · exact ⟨a+n,b,_,by omega,le_rfl,by omega,p,j,i,i,.inl ⟨rfl,l⟩,rfl,rfl⟩
  exact ⟨a,a+n,_,le_rfl,by omega,le_rfl,p,j,i,i+1,.inr ⟨rfl,by omega⟩,rfl,rfl⟩

theorem Match.back {n : ℕ} (h : Match s a b x y) (m : member v y) (gap : a+2*n+1 ≤ b) :
    ∃ c d u, a ≤ c ∧ d ≤ b ∧ c+n ≤ d ∧ Match (widen s) c d u v := by
  obtain ⟨q,t,_,_,_,rfl,rfl⟩ := h
  obtain ⟨p,r,i,rfl⟩ := child m
  have j : p ∈ widen s := .inr (Set.mem_biUnion t r)
  by_cases l : i < a+n+1
  · exact ⟨a+n+1,b,_,by omega,le_rfl,by omega,p,j,i,i,.inl ⟨rfl,l⟩,rfl,rfl⟩
  cases i with
  | zero => omega
  | succ i => exact ⟨a,a+n,_,le_rfl,by omega,le_rfl,p,j,i,i+1,.inr ⟨rfl,by omega⟩,rfl,rfl⟩

def Agree (s : Set Tpl) (a b : ℕ) (σ τ : ℕ → Obj) (p : Formula) :=
  ∀ i, p.free false i → Match s a b (σ i) (τ i)

theorem bounded_match (m : Matrix true p) (f : s.Finite) :
    ∃ n, ∀ a b, n ≤ a → a+n ≤ b → ∀ σ τ, Agree s a b σ τ p → (Sat σ p ↔ Sat τ p) := by
  induction m generalizing s with
  | eq i j =>
    obtain ⟨n,r⟩ := atomic_match f Eq respect_eq
    exact ⟨n,fun _ _ t l _ _ h => r _ _ t (by omega) (h i ⟨rfl,.inl rfl⟩) (h j ⟨rfl,.inr rfl⟩)⟩
  | mem i j =>
    obtain ⟨n,r⟩ := atomic_match f member respect_mem
    exact ⟨n,fun _ _ t l _ _ h => r _ _ t (by omega) (h i ⟨rfl,.inl rfl⟩) (h j ⟨rfl,.inr rfl⟩)⟩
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
    obtain ⟨k,r⟩ := atomic_match (widen_fin f) member respect_mem
    refine ⟨max k (2*n+1),?_⟩
    intro a b lo hi σ τ h
    have u := h j ⟨fun _ => ne.symm,.inl ⟨rfl,.inr rfl⟩⟩
    have step {c d x y} (l : a ≤ c) (g : d ≤ b) (z : c+n ≤ d)
        (q : Match (widen s) c d x y) :
        (member x (σ j) ∧ Sat (update σ i x) p) ↔ (member y (τ j) ∧ Sat (update τ i y) p) := by
      have sub : s ⊆ widen s := Set.subset_union_left
      refine and_congr (r _ _ (by omega) (by omega) q (u.weaken sub l g)) (t c d (by omega) z _ _ ?_)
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

theorem stabilizes (m : Matrix true p) (σ : ℕ → Obj) (r : Lane) :
    ∃ n, ∀ j ≥ n, Sat (update σ 0 (tower r j)) p ↔ Sat (update σ 0 (tower r n)) p := by
  let s : Set Tpl := insert (.inr r) ((Sum.inl ∘ σ) '' {i | i < p.bound})
  have fin : s.Finite := ((Set.finite_lt_nat p.bound).image _).insert _
  obtain ⟨n,t⟩ := bounded_match m fin
  let a := n+1
  refine ⟨a+n,?_⟩
  intro j l
  induction j,l using Nat.le_induction with
  | base => rfl
  | succ j l ih =>
    refine Iff.trans (Iff.symm (t a j (Nat.le_succ _) l _ _ ?_)) ih
    intro i e
    by_cases b : i = 0
    · subst i; rw [update_self,update_self]; exact ⟨_,.inl rfl,j,j+1,.inr ⟨rfl,le_rfl⟩,rfl,rfl⟩
    rw [update_of_ne b,update_of_ne b]
    exact ⟨.inl (σ i),.inr ⟨i,Formula.free_lt e,rfl⟩,0,0,.inl ⟨rfl,Nat.zero_lt_succ _⟩,rfl,rfl⟩

def selected (σ : ℕ → Obj) (p : Formula) : Set Obj :=
  {x | member x (σ 1) ∧ Sat (update σ 0 x) p}

theorem tame_selected (m : Matrix true p) (σ : ℕ → Obj) : Tame (selected σ p) := by
  let g (x : Obj) := {y | y = x ∧ Sat (update σ 0 y) p}
  have e : selected σ p = ⋃ x ∈ col (σ 1), g x := by ext; simp [g,col,selected]
  rw [e]
  apply decompose (columns _) (fun x _ => finite_tame ((Set.finite_singleton x).subset (fun _ h => h.1)))
  intro k f
  obtain ⟨n,t⟩ := stabilizes m σ k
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
    exact .inl ⟨⟨i,rfl⟩,fun a => d (Set.mem_biUnion ⟨a,⟨i,rfl⟩⟩ ⟨rfl,(t i le).mpr h⟩)⟩
  apply finite_tame
  apply r.subset
  intro y z
  obtain ⟨_,⟨_,⟨i,rfl⟩⟩,rfl,b⟩ := Set.mem_iUnion₂.mp z
  exact ⟨i,lt_of_not_ge (fun l => h ((t i l).mp b)),rfl⟩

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

end R5KFairParameters
