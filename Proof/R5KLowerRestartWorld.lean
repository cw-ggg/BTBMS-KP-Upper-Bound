import R5KLowerRestartPaths

/-! 乙二. A finite vocabulary of parameterized price templates, legal
weakening and simultaneous placement of every true path in its scope. -/
set_option autoImplicit false
namespace R5KLowerRestart.Route
open Price
variable {P : Route} {x y z c d : P.Name} {q β : Cost P.Name}

/-- A legal re-reading exists independently of the paying edge. This may use
a later stage than the one at which the larger price first became true. -/
def Legal (P : Route) (x : P.Name) (q : Cost P.Name) := ∃ s, ∀ t ≥ s,
  ∃ p, FitsAt (P.pos x t+1) p ∧ mark < p ∧ q = roll (P.node t) p

theorem Edge.legal (h : P.Fair) (e : P.Edge x y q) : P.Legal x q := by
  obtain ⟨s,k⟩ := e.eventually h
  refine ⟨s,?_⟩
  intro t ht
  obtain ⟨_,_,p,⟨f,_,_,_,l⟩,r⟩ := k t ht
  exact ⟨p,f,l,r⟩

theorem Legal.later (h : P.Legal x q) (l : x < y) : P.Legal y q := by
  obtain ⟨s,k⟩ := h
  refine ⟨s+x.born+y.born,?_⟩
  intro t ht
  obtain ⟨p,f,m,e⟩ := k t (by omega)
  have lt := (lt_at (a := x) (b := y) (t := t) (by omega) (by omega)).mp l
  exact ⟨p,f.mono (by omega),m,e⟩

theorem Edge.lower (fair : P.Fair) (e : P.Edge x y β) (h : P.Legal x q) (l : P.Cheaper q β) :
    P.Edge x y q := by
  obtain ⟨r,v⟩ := e.eventually fair
  obtain ⟨s,w⟩ := h
  obtain ⟨k,l⟩ := l
  let t := r+s+k
  obtain ⟨i,j,p,a,b⟩ := v t (by dsimp [t]; omega)
  obtain ⟨u,f,g,d⟩ := w t (by dsimp [t]; omega)
  have m := l t (by dsimp [t]; omega)
  rw [eval a b] at m
  have eq : q (fun a => P.pos a t) = u.key := by
    rw [d]
    refine Eq.trans ((Certificate.scope f).eq (g := id) ?_) (unit _)
    exact fun _ l => (P.node_spec (l.trans_le (a.bounds.1.trans a.bounds.2))).2
  rw [eq] at m
  obtain ⟨_,p',reg,lt,_⟩ := a
  exact ⟨t,_,_,u,⟨f,p',reg,(show u < p from m).le.trans lt,g⟩,(node_pos i).symm,
    (node_pos j).symm,d⟩

theorem E.lower (fair : P.Fair) (e : P.E β x y) (h : P.Legal x q) (l : P.Cheaper q β) :
    P.E q x y := by
  induction e with
  | single a => exact .single (Edge.lower fair a h l)
  | tail a b ih => exact .tail ih (Edge.lower fair b (h.later (E.lt a)) l)

/-- The shape stores a template and an arity, so the same price can be
listed by several different templates. No minimal-support assumption. -/
abbrev Shape := ℕ × Price

def Listed (S : Finset P.Name) (I : Finset Shape) (q : Cost P.Name) :=
  ∃ d ∈ I, FitsAt d.1 d.2 ∧ ∃ f : ℕ → P.Name, (∀ i, i < d.1 → f i ∈ S) ∧ q = roll f d.2

theorem Listed.move {S T : Finset P.Name} {I : Finset Shape} {f : P.Name → P.Name}
    (h : Listed S I q) (m : ∀ x ∈ S, f x ∈ T) : Listed T I (act f q) := by
  obtain ⟨d,v,k,g,t,rfl⟩ := h
  exact ⟨d,v,k,f ∘ g,fun i hi => m _ (t i hi),rfl⟩

theorem instances (S : Finset P.Name) (I : Finset Shape) : Set.Finite {q | Listed S I q} := by
  classical
  let fill (d : Shape) (v : Fin d.1 → S) (i : ℕ) :=
    if h : i < d.1 then (v ⟨i,h⟩).val else P.last
  let pool (d : Shape) := Set.range fun v => roll (fill d v) d.2
  have k : Set.Finite (⋃ d ∈ I, pool d) := I.finite_toSet.biUnion fun _ _ => Set.finite_range _
  apply k.subset
  rintro q ⟨d,e,l,f,p,rfl⟩
  refine Set.mem_iUnion₂.mpr ⟨d,e,fun a => ⟨f a,(p _ a.isLt)⟩,?_⟩
  funext u
  apply (Certificate.scope l).eq
  intro i hi
  simp [fill,hi]

/-- Finite truth tables can be specified before selecting the placement. -/
theorem mirror (fair : P.Fair) (ctrl : P.E β c d)
    (S : Finset P.Name) (lt : ∀ a ∈ S, a < d) (I : Finset Shape) :
    ∃ f : P.Name → P.Name, StrictMonoOn f S ∧ (∀ a ∈ S, f a < c) ∧
      (∀ a ∈ S, a < c → f a = a) ∧ (∀ a ∈ S, f a ≤ a) ∧
      ∀ a ∈ S, ∀ b ∈ insert d S, ∀ q, Listed S I q → P.E q a b →
      (b = d → P.Cheaper q β) → P.E (act f q) (f a) (dst c d f b) := by
  classical
  let L := ((S ×ˢ (insert d S) ×ˢ (instances S I).toFinset).filter (Request d β)).toList
  obtain ⟨f,m,b,k,l,r⟩ := paths fair ctrl S lt L (fun _ h =>
    (Finset.mem_filter.mp (Finset.mem_toList.mp h)).2)
  refine ⟨f,m,b,k,l,?_⟩
  intro x hx y hy p z e cond
  have ok : Limit d β y p := by
    rcases Finset.mem_insert.mp hy with rfl|h
    · exact .inr ⟨rfl,cond rfl⟩
    exact .inl (lt _ h)
  exact r (x,y,p) (Finset.mem_toList.mpr (Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hx,Finset.mem_product.mpr ⟨hy,by simpa using z⟩⟩,e,ok⟩))

#print axioms E.lower
#print axioms mirror
end R5KLowerRestart.Route

namespace R5KLowerRestart.Route
open Price
variable {P : Route} {x : P.Name} {p : Price} {n : ℕ}

/-- Extend a strictly ordered finite placement, without requiring an embedding
of the infinite set of all permanent names into one finite stage. -/
private theorem extend (g : ℕ → ℕ) (k : ∀ i j, i < j → j < n → g i < g j) :
    ∃ z : Site, ∀ i, i < n → z i = g i := by
  let f (i : ℕ) := if i < n then g i else g (n-1) + (i+1-n)
  have mono : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro i
    by_cases h : i+1 < n
    · simp only [f,if_pos h,if_pos (show i < n by omega)]
      exact k _ _ (Nat.lt_succ_self _) h
    by_cases l : i < n
    · simp only [f,if_neg h,if_pos l,show n-1 = i by omega]; omega
    simp only [f,if_neg h,if_neg l]; omega
  exact ⟨⟨⟨f,mono.injective⟩,mono.le_iff_le⟩,fun i l => if_pos l⟩

theorem legal_roll (f : ℕ → P.Name) (fit : FitsAt n p) (high : mark < p)
    (inc : ∀ i j, i < j → j < n → f i < f j) (early : ∀ i, i < n → f i ≤ x) :
    P.Legal x (roll f p) := by
  obtain ⟨s,b⟩ := eventually_all (R := fun i t => (f i).born ≤ t) (List.range n)
    (fun i _ => ⟨(f i).born,fun _ l => l⟩)
  refine ⟨s+x.born,?_⟩
  intro t ht
  have born : ∀ i, i < n → (f i).born ≤ t := fun i l => b _ (by omega) _ (List.mem_range.mpr l)
  obtain ⟨z,k⟩ := extend (n := n) (fun i => P.pos (f i) t) (fun i j l u =>
    (lt_at (born _ (l.trans u)) (born _ u)).mp (inc i j l u))
  refine ⟨tag z p,Certificate.move fit z.strictMono ?_,by simpa only [tag_mark] using tag_lt z high,?_⟩
  · intro i l
    rw [k _ l]
    exact Nat.lt_succ_of_le (not_lt.mp (mt (lt_at (by omega : x.born ≤ t) (born _ l)).mpr
      (early i l).not_gt))
  · rw [P.retag]; funext u
    apply (Certificate.scope fit).eq
    intro i l
    simp only [Function.comp_apply,k i l,node_pos (born _ l)]

#print axioms legal_roll
end R5KLowerRestart.Route
