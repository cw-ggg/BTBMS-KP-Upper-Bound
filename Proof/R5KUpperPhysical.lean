import R5KUpperTransfer
import R5KPhysPending

/-! Ordinal bounds on real zero-based forests. The empty forest is fixed by
`expand`, so strictness requires an explicit nonempty source. -/
set_option autoImplicit false
namespace R5KUpper
open BTBMS BTBMS.Closure QB.History QB.History.Phys
variable {E F : Forest} {A : Type} [LinearOrder A] {n : ℕ}

theorem reach_le (std : IsStd E) (p : Reach E F) : F ≤ E := by
  obtain ⟨l,p⟩ := p
  induction l generalizing E with
  | nil => cases p; exact le_rfl
  | cons i l ih =>
    rw [follow,Option.bind_eq_some_iff] at p
    obtain ⟨z,step,more⟩ := p
    apply (ih (.expand i std step) more).trans
    by_cases e : E = Tree.empty
    · subst E
      change some Tree.empty = some z at step
      exact (Option.some.inj step).symm.le
    exact (expand_lt e (std_inL std).1 (std_inL std).2.1 step).le

theorem reach_lt (std : IsStd E) (ne : E ≠ Tree.empty) (p : NonemptyReach E F) : F < E := by
  obtain ⟨_|⟨i,l⟩,h,p⟩ := p
  · exact (h rfl).elim
  rw [follow,Option.bind_eq_some_iff] at p
  obtain ⟨z,step,more⟩ := p
  exact (reach_le (.expand i std step) ⟨l,more⟩).trans_lt
    (expand_lt ne (std_inL std).1 (std_inL std).2.1 step)

theorem seed_child (n : ℕ) : R4Forest.child n = inside [[]] [] 0 (Z n) :=
  Option.some.inj ((R4Forest.child_spec n).1.symm.trans (child n))

theorem price_embedding (price : A → Word ℕ) (gen : ∀ a, Generated NLT n (price a))
    (supp : ∀ a, Supported (· < 1) (price a))
    (inc : ∀ ⦃a b⦄, a < b → Below NLT (price a) (price b)) :
    ∃ e : A → R4Forest.Closed n, StrictMono e := by
  have path (a : A) : Reach (R4Forest.child n) (inside [[]] [] 0 (price a)) := by
    rw [seed_child]
    exact realize_run seed_pending ((exact_support natLinear (gen a)).mpr (supp a))
      (valid_Z _) (fun x hx => False.elim (invisible_Z _ x hx)) (std_block n)
  have std := (R4Forest.child_spec n).2.1
  refine ⟨fun a => ⟨_,(path a).std std,reach_le std (path a)⟩,?_⟩
  intro a b l
  exact reach_lt ((path b).std std) (by simp [inside,frame,Tree.empty])
    (seed_stable.lower (gen b) (gen a) (supp b) (supp a) (supp a) ((path b).std std)
      ((key_iff (supp a) (supp b)).mpr (inc l)))

/-- All stages are eligible in this minimum. A transition may wait until
both names are present before changing its mark. -/
structure Restart (A : Type) [LinearOrder A] (n : ℕ) where
  active : ℕ → A → Forest → Prop
  born : A → ℕ
  start : ∀ a, ∃ t E, Reach (R4Forest.child n) E ∧ active t a E
  switch : ∀ {s a E}, active s a E → IsStd E → ∀ b, b < a → ∀ t,
    s ≤ t → born a ≤ t → born b ≤ t →
    E ≠ Tree.empty ∧ ∃ F, NonemptyReach E F ∧ active t b F

theorem Restart.embedding (r : Restart A n) (w : IsWellOrder R4Forest.Below (· < ·)) :
    ∃ e : A → R4Forest.Closed n, StrictMono e := by
  let cells (a : A) : Set (R4Forest.Closed n) := {x | ∃ s, r.active s a x.val}
  have non (a : A) : (cells a).Nonempty := by
    obtain ⟨t,E,p,h⟩ := r.start a
    have std := (R4Forest.child_spec n).2.1
    exact ⟨⟨_,p.std std,reach_le std p⟩,t,h⟩
  have wf := (R4Forest.inclusion n).toRelEmbedding.wellFounded w.wf
  choose e mem least using fun a => wf.has_min (cells a) (non a)
  refine ⟨e,?_⟩
  intro b a lt
  obtain ⟨s,h⟩ := mem a
  obtain ⟨ne,F,p,k⟩ := r.switch h (e a).property.1 b lt (max s (max (r.born a) (r.born b)))
    (le_max_left ..) ((le_max_left ..).trans (le_max_right ..))
    ((le_max_right ..).trans (le_max_right ..))
  have l := reach_lt (e a).property.1 ne p
  let x : R4Forest.Closed n := ⟨F,p.reach.std (e a).property.1,l.le.trans (e a).property.2⟩
  exact lt_of_le_of_lt (not_lt.mp (least b x ⟨_,k⟩)) (show x < e a from l)

/-- A stable outer context admits all prices whose support fits that owner.
The context and the initial bound are fixed for the entire family. -/
theorem stable_prices {O : List Column} {S : Column} {y : ℕ}
    (stable : Stable O S y) (initial : IsStd (inside O S y (Z n)))
    (lt : inside O S y (Z n) < R4Forest.qb)
    (price : A → Word ℕ) (gen : ∀ a, Generated NLT n (price a))
    (supp : ∀ a, Supported (· < O.length) (price a))
    (inc : ∀ ⦃a b⦄, a < b → Below NLT (price a) (price b)) :
    ∃ e : A → R4Forest.Below, StrictMono e := by
  have path (a : A) : Reach (inside O S y (Z n)) (inside O S y (price a)) :=
    realize_run stable.pending ((exact_support natLinear (gen a)).mpr (supp a))
      (valid_Z _) (fun x hx => False.elim (invisible_Z _ x hx)) initial
  refine ⟨fun a => ⟨_,(path a).std initial,(reach_le initial (path a)).trans_lt lt⟩,?_⟩
  intro a b l
  exact reach_lt ((path b).std initial) (by simp [inside,frame,Tree.empty])
    (stable.lower (gen b) (gen a) (supp b) (supp a) (supp a) ((path b).std initial)
      ((key_iff (supp a) (supp b)).mpr (inc l)))

theorem closed_embedding {e : A → R4Forest.Closed n} (he : StrictMono e) :
    ∃ f : A → R4Forest.Below, StrictMono f :=
  ⟨R4Forest.inclusion n ∘ e,fun _ _ l => (R4Forest.inclusion n).map_rel_iff.mpr (he l)⟩

#print axioms price_embedding
#print axioms Restart.embedding
#print axioms stable_prices
end R5KUpper
