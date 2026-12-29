import Mathlib.SetTheory.ZFC.Basic
import R5KFairRegularSource
import R5KFairParametersConflict

/-! The two blocks of ω+ω and finite unions of one-variable images. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairOrdinal
open Function
abbrev Z := ZFSet.{0}

noncomputable def block (z : Z) : ℕ → Z
  | 0 => z
  | i+1 => insert (block z i) (block z i)

def num := block ∅
def small := ZFSet.range num
def upper := block small
def large : Z := small ∪ ZFSet.range upper

theorem block_mem (z x : Z) (n : ℕ) : x ∈ block z n ↔ x ∈ z ∨ ∃ i < n, block z i = x := by
  induction n with
  | zero => simp [block]
  | succ n h => rw [block,ZFSet.mem_insert_iff,h,Nat.exists_lt_succ_right]; grind

theorem block_inj (z : Z) : Injective (block z) := by
  have ne (i j : ℕ) (l : i < j) : block z i ≠ block z j := by
    intro e; exact ZFSet.mem_irrefl _ ((block_mem z _ j).mpr (.inr ⟨i,l,e⟩))
  intro i j e; exact le_antisymm (not_lt.mp (fun l => ne j i l e.symm)) (not_lt.mp (fun l => ne i j l e))

theorem num_mem (x : Z) (n : ℕ) : x ∈ num n ↔ ∃ i < n, num i = x := by
  rw [num,block_mem,or_iff_right (ZFSet.notMem_empty _)]

theorem small_mem (x : Z) : x ∈ small ↔ ∃ i, num i = x := ZFSet.mem_range

theorem upper_mem (x : Z) (n : ℕ) : x ∈ upper n ↔ x ∈ small ∨ ∃ i < n, upper i = x :=
  block_mem small _ _

theorem large_mem (x : Z) : x ∈ large ↔ x ∈ small ∨ ∃ i, upper i = x := by
  rw [large,ZFSet.mem_union,ZFSet.mem_range]

theorem lo_hi (i j : ℕ) : num i ≠ upper j := fun e =>
  ZFSet.mem_irrefl _ ((upper_mem _ j).mpr (.inl ((small_mem _).mpr ⟨i,e⟩)))

theorem large_ne : small ≠ large := fun e => ZFSet.mem_irrefl _ ((large_mem _).mpr (.inr ⟨0,e⟩))

def digit (b : Bool) := block (if b then small else ∅)

theorem digit_index {a b : Bool} {i j : ℕ} (e : digit a i = digit b j) : a = b ∧ i = j := by
  cases a <;> cases b
  · exact ⟨rfl,block_inj ∅ e⟩
  · exact (lo_hi _ _ e).elim
  · exact (lo_hi _ _ e.symm).elim
  exact ⟨rfl,block_inj small e⟩

def Last (x r : Z) := r ∈ x ∧ ∀ s ∈ x, s ∈ r ∨ s = r

theorem Last.unique {x r t : Z} (a : Last x r) (b : Last x t) : r = t := by
  rcases a.2 _ b.1 with h|e
  · exact (b.2 _ a.1).resolve_left (ZFSet.mem_asymm h)
  exact e.symm

open scoped Classical in
def prev (w x : Z) := if h : ∃ r, Last x r then h.choose else w

theorem prev_eq {x r : Z} (w : Z) (h : Last x r) : prev w x = r := by
  rw [prev,dif_pos (show ∃ t, Last x t from ⟨_,h⟩)]; exact Last.unique (Exists.choose_spec _) h

theorem prev_or (w x : Z) : prev w x ∈ x ∨ prev w x = w := by
  unfold prev; split
  · rename_i h; exact .inl h.choose_spec.1
  exact .inr rfl

theorem prev_next (w : Z) (b : Bool) (n : ℕ) : prev w (digit b (n+1)) = digit b n := by
  apply prev_eq
  change Last (insert (digit b n) (digit b n)) _
  exact ⟨ZFSet.mem_insert_iff.mpr (.inl rfl),fun s m => (ZFSet.mem_insert_iff.mp m).symm⟩

abbrev Stream := ℕ → Z
inductive Line (b : Bool) : Stream → Prop
  | const (z : Z) : Line b (fun _ => z)
  | base (k : ℕ) : Line b (fun i => digit b (i+k))
  | duo {f g} : Line b f → Line b g → Line b (fun i => {f i,g i})

inductive Slim : Set Z → Prop
  | lane {b t} : Line b t → Slim (Set.range t)
  | join {s t} : Slim s → Slim t → Slim (s ∪ t)
  | sub {s t} : Slim s → t ⊆ s → Slim t

variable {s t : Set Z} {b : Bool} {f g : Stream}

theorem Slim.single (z : Z) : Slim {z} :=
  (Slim.lane (Line.const (b := false) z)).sub fun _ m => ⟨0, (Set.mem_singleton_iff.mp m).symm⟩

theorem Slim.empty : Slim ∅ := (Slim.single small).sub (Set.empty_subset _)

theorem slim_large : Slim large.toSet := by
  apply ((Slim.lane (Line.base (b := false) 0)).join (Slim.lane (Line.base (b := true) 0))).sub
  intro x m; exact ((large_mem x).trans (or_congr (small_mem x) Iff.rfl)).mp m

theorem slim_small : Slim small.toSet := slim_large.sub (fun x m => (large_mem x).mpr (.inl m))

theorem Slim.duo (a : Slim s) (c : Z) : Slim ((fun x : Z => ({x,c} : Z)) '' s) := by
  induction a with
  | lane l => rw [← Set.range_comp]; exact .lane (l.duo (.const c))
  | join _ _ h k => rw [Set.image_union]; exact h.join k
  | sub _ r h => exact h.sub (Set.image_mono r)

theorem Line.shift (h : Line b f) : Line b (fun n => f (n+1)) := by
  induction h with
  | const z => exact .const z
  | base k => simpa only [Nat.add_assoc] using (Line.base (b := b) (1+k))
  | duo _ _ j k => exact j.duo k

theorem Line.pair (h : Line b f) (k : Line b g) : Line b (fun n => ZFSet.pair (f n) (g n)) := by
  have e : (fun n => ZFSet.pair (f n) (g n)) = (fun n => ({{f n,f n},{f n,g n}} : Z)) := by
    funext n; unfold ZFSet.pair; rw [show ({f n,f n} : Z) = {f n} by ext; simp]
  rw [e]; exact (h.duo h).duo (h.duo k)

def stepPair (w x : Z) := ZFSet.pair x (prev w x)

theorem Slim.steps (a : Slim s) (w : Z) : Slim (stepPair w '' s) := by
  induction a with
  | join _ _ h k => rw [Set.image_union]; exact h.join k
  | sub _ r h => exact h.sub (Set.image_mono r)
  | @lane b t h =>
    rw [← Set.range_comp]
    cases h with
    | const z => exact .lane (Line.const (b := b) _)
    | base k =>
      let f := fun i => digit b (i+k)
      have l : Line b f := .base k
      apply ((Slim.single (stepPair w (f 0))).join (Slim.lane (l.shift.pair l))).sub
      rintro _ ⟨i,rfl⟩
      cases i with
      | zero => exact .inl rfl
      | succ i =>
        right; refine ⟨i,?_⟩; simp only [comp_apply,stepPair,f,Nat.succ_add,prev_next]
    | @duo f g j k =>
      have t := j.duo k
      apply (((Slim.lane (t.pair j)).join (.lane (t.pair k))).join (.lane (t.pair (.const w)))).sub
      rintro _ ⟨i,rfl⟩
      rcases prev_or w {f i,g i} with r|e
      · rcases ZFSet.mem_pair.mp r with e|e
        · exact .inl (.inl ⟨i,congrArg _ e.symm⟩)
        exact .inl (.inr ⟨i,congrArg _ e.symm⟩)
      exact .inr ⟨i,congrArg _ e.symm⟩

def flat (s : Set Z) := {x : Z | ∃ y ∈ s, x ∈ y}

theorem Slim.flatten (a : Slim s) (h : ∀ y ∈ s, Slim y.toSet) : Slim (flat s) := by
  suffices m : ∀ t ⊆ s, (∀ y ∈ t, Slim y.toSet) → Slim (flat t) from m s Set.Subset.rfl h
  clear h
  induction a with
  | sub _ r ih => exact fun _ e => ih _ (e.trans r)
  | join _ _ j k =>
    intro t sub h
    apply ((j (t ∩ _) Set.inter_subset_right (fun _ m => h _ m.1)).join
      (k (t ∩ _) Set.inter_subset_right (fun _ m => h _ m.1))).sub
    rintro x ⟨y,m,r⟩
    exact (sub m).imp (fun e => ⟨y,⟨m,e⟩,r⟩) (fun e => ⟨y,⟨m,e⟩,r⟩)
  | @lane b t l =>
    intro t sub h
    cases l with
    | const z =>
      rcases t.eq_empty_or_nonempty with e|⟨y,m⟩
      · subst t; exact Slim.empty.sub (by simp [flat])
      apply (h _ m).sub
      rintro x ⟨u,i,j⟩; obtain ⟨_,rfl⟩ := sub m; obtain ⟨_,rfl⟩ := sub i; exact j
    | base k =>
      apply slim_large.sub
      rintro x ⟨u,i,j⟩; obtain ⟨n,rfl⟩ := sub i
      cases b
      · obtain ⟨r,_,e⟩ := (num_mem _ _).mp j; exact (large_mem x).mpr (.inl ((small_mem _).mpr ⟨r,e⟩))
      exact (large_mem _).mpr (((upper_mem _ _).mp j).imp_right fun ⟨r,_,e⟩ => ⟨r,e⟩)
    | duo j k =>
      apply ((Slim.lane j).join (.lane k)).sub
      rintro x ⟨u,i,r⟩; obtain ⟨n,rfl⟩ := sub i
      exact (ZFSet.mem_pair.mp r).imp (fun e => ⟨n,e.symm⟩) (fun e => ⟨n,e.symm⟩)

end R5KFairOrdinal
