import R5KFairOrdinalTree

/-! First-order predicates on two independent copies of the natural order. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairEnlarge
open Function
abbrev Point := Bool → ℕ
abbrev Env := ℕ → Point

def push (x : Point) (s : Env) : Env
  | 0 => x
  | i+1 => s i

def tail (s : Env) : Env := fun i => s (i+1)

def Ren (r : Env → Env) := ∀ i b, (∃ j, ∀ s, r s i b = s j b) ∨ ∃ j, ∀ s, r s i b = j

theorem Ren.id : Ren id := fun i _ => .inl ⟨i,fun _ => rfl⟩
theorem Ren.tail : Ren tail := fun i _ => .inl ⟨i+1,fun _ => rfl⟩
theorem Ren.const (s : Env) : Ren (fun _ => s) := fun _ _ => .inr ⟨_,fun _ => rfl⟩
variable {r u : Env → Env}
theorem Ren.comp (a : Ren r) (b : Ren u) : Ren (r ∘ u) := by
  intro i v
  rcases a i v with ⟨j,h⟩|⟨j,h⟩
  · simp only [comp_apply,h]; exact b j v
  exact .inr ⟨j,fun _ => h _⟩

def lift (r : Env → Env) (s : Env) := push (s 0) (r (tail s))
theorem Ren.lift (a : Ren r) : Ren (lift r) := by
  rintro (_|i) b
  · exact .inl ⟨0,fun _ => rfl⟩
  exact (a.comp Ren.tail) i b

inductive Term where
  | var (i : ℕ) | lit (i : ℕ)
  deriving Countable

def get (b : Bool) : Term → Env → ℕ
  | .var i,s => s i b
  | .lit i,_ => i

theorem Ren.term (a : Ren r) (b : Bool) (t : Term) : ∃ v, get b t ∘ r = get b v := by
  cases t with
  | lit i => exact ⟨.lit i,rfl⟩
  | var i =>
    rcases a i b with ⟨j,h⟩|⟨j,h⟩
    · exact ⟨.var j,funext h⟩
    exact ⟨.lit j,funext h⟩

inductive Test where
  | lt (b : Bool) (t u : Term) | neg (p : Test) | both (p q : Test) | ex (p : Test)
  deriving Countable

noncomputable def holds : Test → Env → Prop
  | .lt b t u,s => get b t s < get b u s
  | .neg p,s => ¬holds p s
  | .both p q,s => holds p s ∧ holds q s
  | .ex p,s => ∃ x, holds p (push x s)

def Def (p : Env → Prop) := ∃ t, p = holds t
variable {p q : Env → Prop}
theorem Def.iff (h : Def p) (e : ∀ s, p s ↔ q s) : Def q := funext (fun s => propext (e s)) ▸ h
theorem Def.lt (b : Bool) (t u : Term) : Def (fun s => get b t s < get b u s) := ⟨.lt b t u,rfl⟩
theorem Def.neg (h : Def p) : Def (fun s => ¬p s) := by obtain ⟨a,rfl⟩ := h; exact ⟨.neg a,rfl⟩
theorem Def.and (h : Def p) (g : Def q) : Def (fun s => p s ∧ q s) := by
  obtain ⟨a,rfl⟩ := h; obtain ⟨b,rfl⟩ := g; exact ⟨.both a b,rfl⟩
theorem Def.or (h : Def p) (g : Def q) : Def (fun s => p s ∨ q s) :=
  (h.neg.and g.neg).neg.iff (by intro s; tauto)
theorem Def.ex (h : Def p) : Def (fun s => ∃ x, p (push x s)) := by
  obtain ⟨a,rfl⟩ := h; exact ⟨.ex a,rfl⟩
theorem Def.bot : Def (fun _ => False) := (Def.lt false (.lit 0) (.lit 0)).iff (by simp [get])

theorem Def.ren (h : Def p) (a : Ren r) : Def (p ∘ r) := by
  obtain ⟨t,rfl⟩ := h
  induction t generalizing r with
  | lt b x y =>
    obtain ⟨u,h⟩ := a.term b x; obtain ⟨v,j⟩ := a.term b y
    apply (Def.lt b u v).iff; rw [← h,← j]; exact fun _ => Iff.rfl
  | neg _ ih => exact (ih a).neg
  | both _ _ ih jh => exact (ih a).and (jh a)
  | ex _ ih => exact (ih a.lift).ex

def Apart (k : ℕ) (b : Bool) (s t : Env) := ∃ l ≥ k, ∀ i c,
  if c = b then (s i c ≤ l ∧ t i c = s i c) ∨ (l+k < s i c ∧ t i c = s i c+1)
  else t i c = s i c
variable {s t : Env} {b : Bool} {k m : ℕ}
theorem Apart.mono (h : Apart k b s t) (a : m ≤ k) : Apart m b s t := by
  obtain ⟨l,d,u⟩ := h
  refine ⟨l,a.trans d,fun i c => ?_⟩
  have v := u i c; by_cases eq : c = b <;> simp only [eq,if_true,if_false] at v ⊢ <;> first | assumption | omega

theorem Apart.extend {l : ℕ} (d : l ≥ 2*k+2) (u : ∀ i c,
    if c = b then (s i c ≤ l ∧ t i c = s i c) ∨ (l+(2*k+2) < s i c ∧ t i c = s i c+1)
    else t i c = s i c) (x y : Point)
    (e : ∀ c, c ≠ b → y c = x c)
    (a : (x b ≤ l+k+1 ∧ y b = x b) ∨ (l+k < x b ∧ y b = x b+1)) :
    Apart k b (push x s) (push y t) := by
  rcases a with z|z
  · refine ⟨l+k+1,by omega,?_⟩
    rintro (_|i) c
    · simp only [push]; split
      · subst c; exact .inl z
      exact e c ‹_›
    simp only [push]; have r := u i c; by_cases eq : c = b <;> simp only [eq,if_true,if_false] at r ⊢ <;> first | assumption | omega
  refine ⟨l,by omega,?_⟩
  rintro (_|i) c
  · simp only [push]; split
    · subst c; exact .inr z
    exact e c ‹_›
  simp only [push]; have r := u i c; by_cases eq : c = b <;> simp only [eq,if_true,if_false] at r ⊢ <;> first | assumption | omega

theorem Apart.forth (h : Apart (2*k+2) b s t) (x : Point) : ∃ y, Apart k b (push x s) (push y t) := by
  obtain ⟨l,d,u⟩ := h
  refine ⟨update x b (if x b ≤ l+k+1 then x b else x b+1),Apart.extend d u _ _
    (fun _ e => update_of_ne e _ _) ?_⟩
  rw [update_self]; split <;> omega

theorem Apart.back (h : Apart (2*k+2) b s t) (y : Point) : ∃ x, Apart k b (push x s) (push y t) := by
  obtain ⟨l,d,u⟩ := h
  refine ⟨update y b (if y b ≤ l+k+1 then y b else y b-1),Apart.extend d u _ _
    (fun _ e => (update_of_ne e _ _).symm) ?_⟩
  rw [update_self]; split <;> omega

def bound : Term → ℕ | .lit j => j | .var _ => 0

theorem Def.stable (a : Def p) : ∃ k, ∀ b s t, Apart k b s t → (p s ↔ p t) := by
  obtain ⟨q,rfl⟩ := a
  induction q with
  | lt c u v =>
    refine ⟨max (bound u) (bound v),fun b s t ⟨l,d,h⟩ => ?_⟩
    have aux (r : Term) (j : bound r ≤ l) :
        if c = b then (get c r s ≤ l ∧ get c r t = get c r s) ∨
          (l < get c r s ∧ get c r t = get c r s+1) else get c r t = get c r s := by
      cases r with
      | lit i => simp only [get]; split; exact .inl ⟨j,trivial⟩; trivial
      | var i => simp only [get]; have z := h i c; by_cases eq : c = b <;> simp only [eq,if_true,if_false] at z ⊢ <;> first | assumption | omega
    have a := aux u (by omega); have e := aux v (by omega)
    rw [holds,holds]; by_cases eq : c = b <;> simp only [eq,if_true,if_false] at a e ⊢ <;> omega
  | neg _ ih =>
    obtain ⟨k,h⟩ := ih; exact ⟨k,fun b s t a => not_congr (h b s t a)⟩
  | both _ _ ih jh =>
    obtain ⟨k,h⟩ := ih; obtain ⟨m,j⟩ := jh
    exact ⟨max k m,fun b s t a => and_congr (h b s t (a.mono (le_max_left _ _)))
      (j b s t (a.mono (le_max_right _ _)))⟩
  | ex _ ih =>
    obtain ⟨k,h⟩ := ih; refine ⟨2*k+2,fun b s t a => ⟨?_,?_⟩⟩
    · rintro ⟨x,m⟩; obtain ⟨y,e⟩ := a.forth x; exact ⟨y,(h b _ _ e).mp m⟩
    rintro ⟨y,m⟩; obtain ⟨x,e⟩ := a.back y; exact ⟨x,(h b _ _ e).mpr m⟩

end R5KFairEnlarge
