import R5KCollapseSeed

/-! The direct limit of a single graph run. Each slot has a unique
birth, including births after an arbitrarily long wait. -/
set_option autoImplicit false
namespace R5KCollapse
open BTBMS QB.History.Phys Price

structure Route (n : ℕ) where
  graph : ℕ → Stage
  start : Initial (graph 0) n
  step : ∀ t, Turn (graph t) (graph (t+1))

namespace Route
variable {n : ℕ} (P : Route n) {s t i : ℕ}

noncomputable def followAt (s : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) id fun t f => if s ≤ t then (P.step t).old ∘ f else id

theorem follow_eq (s t : ℕ) : P.followAt s (t+1) =
    if s ≤ t then (P.step t).old ∘ P.followAt s t else id := rfl

theorem follow_zero (h : t ≤ s) : P.followAt s t = id := by
  cases t with
  | zero => rfl
  | succ t => rw [P.follow_eq,if_neg (by omega)]

theorem follow_next (h : s ≤ t) : P.followAt s (t+1) i = (P.step t).old (P.followAt s t i) := by
  rw [P.follow_eq,if_pos h]; rfl

theorem follow_mono (s t : ℕ) : StrictMono (P.followAt s t) := by
  induction t with
  | zero => exact strictMono_id
  | succ t ih =>
    rw [P.follow_eq]; split
    · exact (P.step t).old_lt.comp ih
    exact strictMono_id

theorem follow_width (h : s ≤ t) (e : i < (P.graph s).width) :
    P.followAt s t i < (P.graph t).width := by
  induction t, h using Nat.le_induction with
  | base => rwa [P.follow_zero le_rfl]
  | succ t le ih => rw [P.follow_next le]; exact (P.step t).range ih

@[ext] structure Name where
  born : ℕ
  original : ℕ
  ok : original < (P.graph born).width
  fresh : ∀ u, born = u+1 → ∀ x, x < (P.graph u).width → original ≠ (P.step u).old x

noncomputable def pos (a : P.Name) (t : ℕ) := P.followAt a.born t a.original

variable {P} {a b c : P.Name}

theorem width (h : a.born ≤ t) : P.pos a t < (P.graph t).width := P.follow_width h a.ok

theorem next (h : a.born ≤ t) : P.pos a (t+1) = (P.step t).old (P.pos a t) := P.follow_next h

theorem begins (a : P.Name) : P.pos a a.born = a.original := by rw [pos,P.follow_zero le_rfl]; rfl

theorem slot (P : Route n) (t : ℕ) (h : i < (P.graph t).width) :
    ∃ a : P.Name, a.born ≤ t ∧ P.pos a t = i := by
  induction t generalizing i with
  | zero => exact ⟨⟨0,i,h,by intros; omega⟩,le_rfl,begins _⟩
  | succ t ih =>
    by_cases f : ∀ x, x < (P.graph t).width → i ≠ (P.step t).old x
    · exact ⟨⟨t+1,i,h,by intro u k; cases Nat.succ.inj k; exact f⟩,le_rfl,begins _⟩
    push Not at f
    obtain ⟨x,e,rfl⟩ := f
    obtain ⟨a,g,r⟩ := ih e
    exact ⟨a,by omega,by rw [next g,r]⟩

theorem uniq (ha : a.born ≤ t) (hb : b.born ≤ t) (e : P.pos a t = P.pos b t) : a = b := by
  induction t with
  | zero =>
    apply Name.ext (by omega)
    exact e
  | succ t ih =>
    rcases Nat.lt_or_eq_of_le ha with h|h <;> rcases Nat.lt_or_eq_of_le hb with k|k
    · have u : a.born ≤ t := Nat.le_of_lt_succ h
      have v : b.born ≤ t := Nat.le_of_lt_succ k
      rw [next u,next v] at e
      exact ih u v ((P.step t).old_lt.injective e)
    · have u : a.born ≤ t := Nat.le_of_lt_succ h
      rw [next u,show P.pos b (t+1) = b.original by rw [← k,begins]] at e
      exact (b.fresh t k _ (width u) e.symm).elim
    · have v : b.born ≤ t := Nat.le_of_lt_succ k
      rw [next v,show P.pos a (t+1) = a.original by rw [← h,begins]] at e
      exact (a.fresh t h _ (width v) e).elim
    · apply Name.ext (h.trans k.symm)
      rw [show P.pos a (t+1) = a.original by rw [← h,begins],
        show P.pos b (t+1) = b.original by rw [← k,begins]] at e
      exact e

def Earlier (a b : P.Name) := ∃ t, a.born ≤ t ∧ b.born ≤ t ∧ P.pos a t < P.pos b t

theorem compare_at (ha : a.born ≤ t) (hb : b.born ≤ t) :
    Earlier a b ↔ P.pos a t < P.pos b t := by
  have stable {s u} (l : a.born ≤ s) (m : b.born ≤ s) (le : s ≤ u) :
      P.pos a u < P.pos b u ↔ P.pos a s < P.pos b s := by
    induction u, le using Nat.le_induction with
    | base => rfl
    | succ u e ih => rw [next (l.trans e),next (m.trans e),(P.step u).old_lt.lt_iff_lt,ih]
  refine ⟨?_,fun l => ⟨_,ha,hb,l⟩⟩
  rintro ⟨s,l,m,h⟩
  exact (stable ha hb (le_max_right s t)).mp ((stable l m (le_max_left s t)).mpr h)

noncomputable instance : LinearOrder P.Name := by
  classical
  letI : LT P.Name := ⟨Earlier⟩
  letI : LE P.Name := ⟨fun a b => ¬Earlier b a⟩
  have le {a b : P.Name} {t} (ha : a.born ≤ t) (hb : b.born ≤ t) :
      a ≤ b ↔ P.pos a t ≤ P.pos b t := not_congr (compare_at hb ha) |>.trans not_lt
  exact {
    le_refl := fun a => (le (a := a) le_rfl le_rfl).mpr le_rfl
    le_trans := by
      intro a b c h k
      let t := a.born+b.born+c.born
      have ha : a.born ≤ t := by dsimp [t]; omega
      have hb : b.born ≤ t := by dsimp [t]; omega
      have hc : c.born ≤ t := by dsimp [t]; omega
      exact (le ha hc).mpr (((le ha hb).mp h).trans ((le hb hc).mp k))
    le_antisymm := by
      intro a b h k
      have ha := le_max_left a.born b.born
      have hb := le_max_right a.born b.born
      exact uniq ha hb (le_antisymm ((le ha hb).mp h) ((le hb ha).mp k))
    le_total := by
      intro a b
      have ha := le_max_left a.born b.born
      have hb := le_max_right a.born b.born
      exact (le_total _ _).imp (le ha hb).mpr (le hb ha).mpr
    lt_iff_le_not_ge := by
      intro a b
      have ha := le_max_left a.born b.born
      have hb := le_max_right a.born b.born
      exact (compare_at ha hb).trans (by rw [le ha hb,le hb ha,lt_iff_le_not_ge])
    toDecidableLE := Classical.decRel _ }

theorem lt_at (ha : a.born ≤ t) (hb : b.born ≤ t) :
    a < b ↔ P.pos a t < P.pos b t := compare_at ha hb

def last (P : Route n) : P.Name := ⟨0,1,by rw [P.start.width];decide,by intros;omega⟩

theorem max_at (P : Route n) (t : ℕ) : P.pos P.last t + 1 = (P.graph t).width := by
  induction t with
  | zero => rw [P.start.width]; rfl
  | succ t ih =>
    have e := (P.step t).lt
    have k := (P.step t).bound
    rw [next (show P.last.born ≤ t from Nat.zero_le _), (P.step t).width,Turn.old,QB.shift,
      if_pos (by omega)]
    omega

theorem greatest (a : P.Name) : a ≤ P.last := by
  apply not_lt.mp
  rw [lt_at (show P.last.born ≤ a.born from Nat.zero_le _) le_rfl]
  have := P.max_at a.born
  have := width (a := a) le_rfl
  omega

end Route
end R5KCollapse
