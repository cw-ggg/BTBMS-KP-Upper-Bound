import R5KHostAddressPhysical

/-! 固定晚标签的落点会限制所有扩张。单一完整保护块已能越过整个永久名积。 -/
set_option autoImplicit false
noncomputable section
namespace R5KHostAddress
open Ordinal OneY.PairPTO OneY.PairPTO.ACA Calibration OmegaY.PTO.Gap
open R5KFullRoute R5KFairOrdinary R5KUniformSource R5TRExtraComplete
open scoped Ordinal Classical

theorem early_row (x : Row host) (y : Chosen) (h : key x.val < label y) : Prior host x y.val :=
  (R5KSeedSource.lex_iff RawModel.standardModel _ _).mpr (.inl h)

theorem unbounded (x : Row host) : ∃ y : Chosen, Prior host x y.val := by
  obtain ⟨_,_,h,v,_⟩ := beyond_power (key x.val)
  exact ⟨put v 0,early_row x _ (by rwa [put_label])⟩

/-- 允许放宽到任意普通词，甚至不要求旧落点完全相等，只保留其中一条共尾子列的上界。 -/
theorem pinned (f : Prior host ↪r BTBMS.Std.lt) (z : BTBMS.Std)
    (a : ∀ k : ℕ, ∃ y : Chosen, k < label y ∧ (f y.val).val ≤ z.val) : κ ≤ ρ z := by
  letI := globalWO
  letI := host.wo
  have below (x : Row host) : BTBMS.Std.lt (f x) z := by
    obtain ⟨y,t,l⟩ := a (key x.val)
    exact lt_of_lt_of_le (show (f x).val < (f y.val).val from
      f.map_rel_iff.mpr (early_row x y t)) l
  let g : Prior host ↪r R5KWideSeed.prior z := {
    toFun := fun x => ⟨f x,below x⟩
    inj' := fun _ _ e => f.injective (congrArg Subtype.val e)
    map_rel_iff' := f.map_rel_iff }
  exact height.ge.trans (g.ordinal_type_le.trans_eq (type_subrel _ z))

theorem displacement (f : Prior host ↪r BTBMS.Std.lt) (h : ρ R5KWideSeed.top < κ) :
    ∃ k : ℕ, ∀ y : Chosen, k < label y → (address y).val.val < (f y.val).val := by
  by_contra! bad
  apply h.not_ge (pinned f R5KWideSeed.top ?_)
  intro k
  obtain ⟨y,l,m⟩ := bad k
  exact ⟨y,l,m.trans (show (address y).val.val < R5KWideSeed.top.val from
    (R5KWideSeed.stack (cell y)).property).le⟩

theorem obstruction (a : A < κ) (k : ℕ) :
    ∃ (Q : Declared.Order) (T : Presentation) (n : ℕ), SourceTree Q ∧ Q.otp = M * ω ∧
      Seal (R5KClosure.whole Q.full) T ∧ k < stamp n T.index ∧ test (stamp n T.index) ∧
      M * ω < T.otp ∧ ¬Nonempty (T.lt ↪r R5KWideSeed.order) ∧ ¬Approved (stamp n T.index) := by
  have m : M < κ := by
    have t := isPrincipal_add_omega0_opow (epsilonAbove A)
    rw [epsilonAbove_fixed] at t
    have b : ω < A := high.trans_le (min_le_right ..)
    rw [ordinary.2.2.2.2.2.2.1]
    exact (t (epsilonAbove_lt A) ((one_lt_omega0.trans b).trans (epsilonAbove_lt A))).trans
      (R5KClosure.jump a)
  obtain ⟨Q,p,e⟩ := source_iff.mpr (R5KWideSeed.spectrum m)
  obtain ⟨T,s⟩ := protect (R5KClosure.primitive Q.full) (R5KClosure.arithmetic Q p.1)
  have v := (e.ge.trans Q.bound).trans_lt (((epsilonAbove_lt _).trans_le
    (R5KClosure.dominates Q.full)).trans s.growth)
  obtain ⟨i,b⟩ := (Derivation.original _).mpr s.proof
  obtain ⟨n,l,t⟩ := long_ticket b k
  letI := T.wo
  letI := o
  refine ⟨Q,T,n,p,e,s,l.trans_le ((Nat.left_le_pair ..).trans (Nat.left_le_pair ..)),
    (stamp_test _ _ s.plain).mpr t,v,?_,?_⟩
  · rintro ⟨g⟩; exact v.not_ge (g.ordinal_type_le.trans_eq R5KWideSeed.Joint.size)
  intro r
  exact v.not_ge (((copy s.plain r).ordinal_type_le.trans_eq exact_size.1).trans
    ((min_le_right ..).trans ((typein_lt_type _ _).trans
      (mass_lt.trans R5KWideSeed.margin)).le))

end R5KHostAddress
