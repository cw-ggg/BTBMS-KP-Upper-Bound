import R4HistorySeed

/-! Remaining local obligations for realizing a run in one fixed outer
context. Only a first-head trim and a smaller-label write are parameters.
Their inputs must already be standard. -/
set_option autoImplicit false
namespace QB.History.Phys
open BTBMS
variable {O : List Column} {S : Column} {y n : Nat} {U V : Word Nat} {e v w : F}

def Reach (e v : F) : Prop := ∃ l, follow e l = some v
def NonemptyReach (e v : F) : Prop := ∃ l, l ≠ [] ∧ follow e l = some v

theorem follow_append (e : F) (l k : List Nat) :
    follow e (l ++ k) = (follow e l).bind (fun a => follow a k) := by
  induction l generalizing e with
  | nil => rfl
  | cons i l ih => simp [follow,ih,Option.bind_assoc]

theorem Reach.std (p : Reach e v) (h : IsStd e) : IsStd v :=
  p.elim fun _ g => follow_std h g

theorem Reach.then_pos (p : Reach e v) (q : NonemptyReach v w) : NonemptyReach e w := by
  obtain ⟨l,h⟩ := p
  obtain ⟨k,hk,g⟩ := q
  exact ⟨l ++ k,List.append_ne_nil_of_right_ne_nil l hk,by rw [follow_append,h]; exact g⟩

theorem NonemptyReach.reach (p : NonemptyReach e v) : Reach e v := by
  obtain ⟨l,_,g⟩ := p
  exact ⟨l,g⟩

theorem NonemptyReach.single {i : Nat} (h : expand e i = some v) : NonemptyReach e v :=
  ⟨[i],by simp,by simp [follow,h]⟩

structure Pending (O : List Column) (S : Column) (y : Nat) : Prop where
  trim : ∀ P c q, Valid (P ++ [⟨some c,q⟩]) → Supported (· < O.length) (P ++ [⟨some c,q⟩]) →
    IsStd (inside O S y (P ++ [⟨some c,q⟩])) →
    Reach (inside O S y (P ++ [⟨some c,q⟩])) (prepared O S y P [] c)
  write : ∀ P p q x, Valid (P ++ [⟨some p,q⟩]) → Supported (· < O.length) (P ++ [⟨some p,q⟩]) →
    IsStd (inside O S y (P ++ [⟨some p,q⟩])) → x < O.length → Allows NLT q x →
    NonemptyReach (inside O S y (P ++ [⟨some p,q⟩])) (inside O S y (P ++ [atom p x,atom p x]))

theorem realize_step (b : Pending O S y) (a : Step NLT (· < O.length) U V)
    (hu : Valid U) (su : Supported (· < O.length) U) (he : IsStd (inside O S y U)) :
    NonemptyReach (inside O S y U) (inside O S y V) := by
  cases a with
  | @act P r t a =>
    have hv := (valid_last.mp hu).1
    have hs : Supported (· < O.length) P := fun x hx => su x (visible_append.mpr (.inl hx))
    cases a with
    | erase => rw [List.append_nil]; exact .single (expand_erase su hu)
    | first q n hd => exact (b.trim _ _ q hu su he).then_pos (.single (expand_first hv hs hd n))
    | second p n hd => exact .single (expand_second hv hs hd p n)
    | write p hx h => exact b.write _ p _ _ hu su he hx h

theorem realize_run (b : Pending O S y) (p : Run NLT (· < O.length) U V)
    (hu : Valid U) (su : Supported (· < O.length) U) (he : IsStd (inside O S y U)) :
    Reach (inside O S y U) (inside O S y V) := by
  induction p with
  | nil => exact ⟨[],rfl⟩
  | cons a _ ih =>
    have step := (realize_step b a hu su he).reach
    obtain ⟨l,h⟩ := ih (a.valid hu) (run_supported a.run su) (step.std he)
    obtain ⟨k,g⟩ := step
    exact ⟨k ++ l,by rw [follow_append,g]; exact h⟩

/-- Compare at the original owners, execute at O.length. The target must
also be available at that execution site. -/
theorem realize_lower {m : Nat} (b : Pending O S y) (p : Generated NLT n U) (q : Generated NLT m V)
    {u : Nat} (su : Supported (· < O.length) U) (sv : Supported (· < u) V)
    (here : Supported (· < O.length) V) (he : IsStd (inside O S y U))
    (h : keyCmp (relKey u (height u V)) (relKey O.length (height O.length U)) = .lt) :
    NonemptyReach (inside O S y U) (inside O S y V) := by
  obtain ⟨T,g,a⟩ := (lower_key p q su sv).mp h
  have hu := run_valid p (valid_Z _)
  have g' := run_mono g here
  have pre := realize_run b g' hu su he
  exact pre.then_pos (realize_step b (a.mono here) (run_valid g' hu) (run_supported g' su) (pre.std he))

/-- The true seed has exactly one earlier outer position, so label 0 is
available. Its multiplicity in U is unrestricted. -/
theorem from_seed (b : Pending [[]] [] 0) (h : Generated NLT n U) (hs : Supported (· < 1) U) :
    IsStd (inside [[]] [] 0 U) := by
  have p := (exact_support natLinear h).mpr hs
  exact (realize_run b p (valid_Z _) (fun x hx => False.elim (invisible_Z _ x hx))
    (std_block n)).std (std_block n)

#print axioms realize_lower
#print axioms from_seed
end QB.History.Phys
