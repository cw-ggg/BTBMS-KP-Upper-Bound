import R5KCollapseExpose

/-! Reading consumes the helper's own path. A stack of k helpers only
needs the link from each helper to its immediate predecessor. -/
set_option autoImplicit false
namespace R5KCollapse
open BTBMS QB QB.History QB.History.Phys Price
variable {a b c j i n t : ℕ} {T U : Tape} {p q : Price}

structure Read (T U : Tape) (j c : ℕ) : Prop where
  path : NonemptyReach (forest T (j+1)) (forest U (j+1))
  good : Good U (j+1)
  left : Left T U j
  inherit : ∀ {a q}, Link T q c a → Link U q j a

theorem read (std : IsStd (forest T (j+1))) (g : Good T (j+1)) (path : Link T help j c) :
    ∃ U, Read T U j c := by
  obtain ⟨U,h⟩ := expose std g path (low_fits j) low_help (Nat.zero_lt_succ 0)
  have le : j+1 ≤ j+1*(j-c) := by have := path.lt; omega
  exact ⟨U,pos_trans h.path (trim le (h.path.reach.std std)),fun i hi => h.good i (hi.trans_le le),
    h.left,fun z => h.inherit z⟩

inductive Crew (T : Tape) (t : ℕ) : ℕ → ℕ → Prop where
  | zero : Crew T t 0 t
  | add {n i j : ℕ} : Crew T t n i → Link T help j i → Crew T t (n+1) j

theorem Crew.le (h : Crew T t n i) : t ≤ i := by
  induction h with
  | zero => exact le_rfl
  | add _ l ih => exact ih.trans l.lt.le

theorem Crew.pop (h : Crew T t (n+1) j) :
    Link T help j t ∧ ∃ i, i < j ∧ Crew T t n i := by
  cases h with
  | @add _ i _ h p =>
    refine ⟨?_,i,p.lt,h⟩
    induction h generalizing j with
    | zero => exact p
    | add _ e ih => exact ih (p.trans e)

theorem Crew.left (h : Crew T t n i) (l : Left T U j) (u : i < j) : Crew U t n i := by
  induction h with
  | zero => exact .zero
  | add _ z ih => exact .add (ih (z.lt.trans u)) (l.link z u)

theorem Crew.send {d : ℕ} (h : Crew T t n i) (r : Image T U j c d) (u : i < j) :
    Crew U (shift c d t) n (shift c d i) := by
  induction h with
  | zero => exact .zero
  | add _ z ih =>
    have e := r.send u z
    rw [lift_fixed (help_fits c)] at e
    exact .add (ih (z.lt.trans u)) e

theorem refill (std : IsStd (forest T (j+1))) (g : Good T (j+1)) (path : Link T mark j t)
    (n : ℕ) : ∃ U i, Left T U j ∧ Crew U t (n+1) i ∧ Good U (i+1) ∧
      NonemptyReach (forest T (j+1)) (forest U (i+1)) := by
  obtain ⟨U,h⟩ := expose std g path (help_fits j) help_mark (Nat.zero_lt_succ n)
  obtain ⟨δ,L,k,s,r⟩ := h.data
  have edges (m : ℕ) (le : m ≤ n) : Link U help (j+m*(j-t)) (t+m*(j-t)) := by
    have a := lift_mono t (m*(j-t)) k
    rw [lift_fixed (help_fits t)] at a
    have e := List.mem_map_of_mem (f := moved t (m*(j-t))) s.sends
    rw [← (r.2 m (Nat.lt_succ_of_le le)).1] at e
    simp only [moved,shift,le_refl,if_true] at e
    exact .one e (Nat.add_lt_add_right path.lt _) a
  have l := path.lt
  have crew (m : ℕ) (le : m ≤ n) : Crew U t (m+1) (j+m*(j-t)) := by
    induction m with
    | zero => simpa using Crew.add Crew.zero (show Link U help j t by simpa using edges 0 le)
    | succ m ih =>
      have e := edges (m+1) le
      rw [show t+(m+1)*(j-t) = j+m*(j-t) by rw [Nat.succ_mul]; omega] at e
      exact .add (ih (by omega)) e
  have le : j+n*(j-t)+1 ≤ j+(n+1)*(j-t) := by rw [Nat.succ_mul]; omega
  exact ⟨U,_,h.left,crew n le_rfl,fun _ v => h.good _ (v.trans_le le),
    pos_trans h.path (trim le (h.path.reach.std std))⟩

end R5KCollapse
