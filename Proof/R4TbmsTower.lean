import R4TbmsFirst

/-! The last two points in a fair order are consecutive. Hence every
    noninitial stage admits additive room above it inside the very next one. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R4Tbms
open IBLP IBLP.WF030 IBLP.Shift Ordinal TBMS.PTO
open scoped Ordinal
noncomputable section

section
open TBMS.PTO.Fair
variable (L : ℕ → ℕ → Prop)

theorem adjacent (m : ℕ) : (atTime L m).pos 0 + 1 = (atTime L m).pos 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let d := event L m
    have small : d.c ≤ (atTime L m).pos 0 := by
      have last := last_position L m
      have h : d.u < (atTime L m).n := d.un
      have := d.cu
      omega
    rw [Fair.next,d.position (run L m).pulse.1,d.position (run L m).pulse.2.1,
      old_ge small,old_ge (small.trans (Nat.le_of_succ_le ih.le))]
    change (atTime L m).pos 0 + (d.u-d.c) + 1 = (atTime L m).pos 1 + (d.u-d.c)
    omega

theorem fair_height [IsWellOrder ℕ (Fair.Lt L)] :
    typein (Fair.Lt L) 1 = Order.succ (typein (Fair.Lt L) 0) := by
  refine le_antisymm ?_ (Order.succ_le_iff.mpr ((typein_lt_typein _).mpr (Fair.witness L).lt))
  apply le_of_forall_lt
  intro α h
  obtain ⟨i,rfl⟩ := typein_surj _ (h.trans (typein_lt_type _ _))
  have hi := (typein_lt_typein _).mp h
  have a := by_time (L:=L) (le_refl i)
  have b := (run L i).pulse
  have j := (at_iff a b.2.1).mp hi
  have p := adjacent L i
  rcases lt_or_eq_of_le (show (atTime L i).pos i ≤ (atTime L i).pos 0 by omega) with l|e
  · exact ((typein_lt_typein _).mpr ((at_iff a b.1).mpr l)).trans (Order.lt_succ _)
  rw [(atTime L i).unique a b.1 e]
  exact Order.lt_succ _

end

/-- The upper comparison uses the exponent of the *last point* of stage n,
    which is strictly above the rank of its penultimate point. -/
theorem room (n : ℕ) (hn : 1 ≤ n) : ∃ μ : Ordinal.{0}, Tower.rank n < μ ∧
    μ < Tower.rank (n+1) ∧ IsPrincipal (· + ·) μ := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  let L := Tower.rel n
  letI : IsWellOrder ℕ (Fair.Lt L) := Tower.wo (n+1)
  letI : IsWellOrder ℕ (Fair.Lt (Tower.rel (n+1))) := Tower.wo (n+2)
  let W := Fair.witness (Tower.rel (n+1))
  let ξ := typein (Fair.Lt L) 1
  have hξ : ξ < Tower.rank (n+1) := typein_lt_type _ _
  refine ⟨ω ^ ξ,?_,(W.bound hξ).trans_lt (typein_lt_type _ _),isPrincipal_add_omega0_opow _⟩
  have h : typein (Fair.Lt L) 0 < ξ := (Order.lt_succ _).trans_eq (fair_height L).symm
  have lim := isSuccLimit_opow_left isSuccLimit_omega0 (bot_le.trans_lt h).ne'
  have small : typein (Fair.Lt L) 0 < ω ^ ξ := h.trans_le (isNormal_opow one_lt_omega0).strictMono.le_apply
  change type (Fair.Lt L) < _
  rw [Fair.type_eq,fair_height]
  exact lim.succ_lt (lim.succ_lt small)

#print axioms adjacent
#print axioms fair_height
#print axioms room

variable {cut : Ordinal.{0}} {n : ℕ}

theorem level_space (hn : 1 ≤ n) :
    ω+Tower.rank n+ω+ω+(R four+1)+1 < Tower.rank (n+1) ∧ R four+1 < Tower.rank (n+1) := by
  obtain ⟨μ,lo,hi,p⟩ := room n hn
  have w := (Tower.start.symm.trans_le (Tower.increasing.monotone (Nat.zero_le n))).trans_lt lo
  have u := one_lt_omega0.trans w
  have f := (YNext.one.trans_le (Tower.bms_bound.trans (Tower.increasing.monotone hn))).trans_lt lo
  exact ⟨(p (p (p (p (p w lo) w) w) (p f u)) u).trans hi,(p f u).trans hi⟩

theorem uniform_two (hn : 1 ≤ n) (g : Fence cut (Tower.rank n)) :
    ∃ γ < Tower.rank (n+2), ∀ Y, Built (R four) Y → R Y < cut → R Y ≤ γ := by
  letI : IsWellOrder ℕ (Fair.Lt (Tower.rel (n+1))) := Tower.wo (n+2)
  let W := Fair.witness (Tower.rel (n+1))
  obtain ⟨a,b⟩ := level_space hn
  exact ⟨_,typein_lt_type _ W.p,fun _ p lt => static_built W a b g p lt⟩

theorem first_two (hn : 1 ≤ n) (g : Fence (R Next.Twin.first) (Tower.rank n)) :
    R Next.Twin.first < Tower.rank (n+2) := by
  obtain ⟨γ,l,h⟩ := uniform_two hn g
  rw [Further.Ferry.exact_first]
  exact (Ordinal.iSup_le_iff.mpr (fun i => h _ (row_built i) (Further.Ferry.below i))).trans_lt l

/-- The same two-step estimate also controls all of the old Grove and
    Crowned constructions seeded anywhere up to the prior stage, with no exceptional hypothesis. -/
theorem grove_two {α : Ordinal.{0}} (hn : 1 ≤ n) (ha : α ≤ Tower.rank n) : ∃ γ < Tower.rank (n+2),
    (∀ Y, Grove.Built α Y → R Y ≤ γ) ∧ (∀ Y, Grove.Crowned α Y → R Y ≤ γ) := by
  letI : IsWellOrder ℕ (Fair.Lt (Tower.rel (n+1))) := Tower.wo (n+2)
  let W := Fair.witness (Tower.rel (n+1))
  obtain ⟨μ,lo,hi,p⟩ := room n hn
  have w := (Tower.start.symm.trans_le (Tower.increasing.monotone (Nat.zero_le n))).trans_lt lo
  have u := one_lt_omega0.trans w
  have f := (YNext.one.trans_le (Tower.bms_bound.trans (Tower.increasing.monotone hn))).trans_lt lo
  have a := (p (p (p (p w w) w) (p f u)) u).trans hi
  have h (Y) (g : Grove.Built α Y) := Grove.static_built W a ((p (ha.trans_lt lo) u).trans hi) g
  refine ⟨_,typein_lt_type _ W.p,h,?_⟩
  intro Y c
  cases c with
  | close r e v g p =>
    rw [expand_lim (sound030.ofPath p) (by rw [Grove.crownAt,lead,lastLine];exact Nat.zero_lt_succ _)]
    refine Ordinal.iSup_le_iff.mpr fun i => ?_
    rw [Grove.crown_op p]
    exact h _ (Grove.joint_built p r e v g (i+1))

theorem grove_three : ∃ γ < Tower.rank 3,
    (∀ Y, Grove.Built (R four) Y → R Y ≤ γ) ∧ (∀ Y, Grove.Crowned (R four) Y → R Y ≤ γ) :=
  grove_two (n:=1) le_rfl (YNext.one.trans_le Tower.bms_bound)

#print axioms grove_two
#print axioms level_space
#print axioms uniform_two
#print axioms first_two
#print axioms grove_three
end
end OrdinalBridge.TbmsLower.Higher.Multi.R4Tbms
