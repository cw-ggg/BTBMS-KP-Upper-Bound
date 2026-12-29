import R5KFairRepairScene
set_option autoImplicit false
noncomputable section
namespace R5KFairRepair
open R5KLowerGap R5KWorlds R5KFairCheckpoint R5KFairBoundary Ordinal OmegaY.PTO.Gap
open R5KFairSpan (Persistent Threshold)
open R5KFairLevels (O)
open R5KFairCompile (OrderD)
open R5KFairCutTrace (Repair)
open R5KLowerRestart.FairRun (graph)
open R5KFairSimultaneous (Essential)
open OneY.PairPTO.ACA.Second R4Logic GapStudy.Separation
variable {o : OrderD} {P Q : Declared.Order} {μ ν ξ : ℕ → O} {F : Set Formula}

def KeyLasts (o : OrderD) (Q : Declared.Order) := ∀ n, ∃ i, Charge o n Q i

theorem lasts_iff : Lasts o Q ↔ Persistent o Q ∧ KeyLasts o Q := by
  constructor
  · intro a
    exact ⟨fun n => (a n).imp fun _ h => h.2,fun n => (a n).imp fun _ h => h.1⟩
  rintro ⟨a,b⟩ n
  obtain ⟨i,k⟩ := a n
  obtain ⟨j,t⟩ := b n
  rcases le_total (rank Q i) (rank Q j) with e|e
  · exact ⟨j,t,k.above e⟩
  exact ⟨i,t.above e,k⟩

structure KeyPrices (o : OrderD) (ν : ℕ → O) : Prop where
  law : ∀ n Q i, Charge o (15+n) Q i ↔ ν n ≤ rank Q i
  strict : ∀ n, ν n < peak ν
  high : upper ≤ peak ν

theorem key_prices (h : KeyLasts o P) : ∃ ν, KeyPrices o ν := by
  letI := P.full.wo
  have first (n : ℕ) : ∃ i, Charge o (15+n) P i ∧ R5KFairBoundary.Floor o (15+n) (rank P i) := by
    obtain ⟨i,a,b⟩ := P.full.wo.wf.has_min {i | Charge o (15+n) P i} (h _)
    refine ⟨i,a,?_⟩
    intro Q j c
    by_contra! l
    obtain ⟨z,k,e⟩ := predecessor P l
    exact b z (c.above e.ge) k
  choose f g using first
  let ν := fun n => rank P (f n)
  refine ⟨ν,fun n Q i => ⟨fun a => (g n).2 a,fun l => (g n).1.above l⟩,?_,?_⟩
  · intro n
    have pos : 0 < ν n := one_pos.trans_le (floor R5KFairLevels.one ((g n).1.lower (by omega)))
    have le : ν n ≤ P.full.otp := (typein_lt_type P.full.lt (f n)).le
    have u := R5KFairBoundary.gain (g n).2 (by omega) le
    have a := floor (R5KFairBoundary.raise u pos 1) ((g (n+3)).1.lower (by omega))
    have lt : ν n < ν n * omega0 ^ ((1 : ℕ) : O) := by
      simpa using (isNormal_mul_right pos).strictMono one_lt_omega0
    exact lt.trans_le (a.trans (Ordinal.le_iSup ν _))
  by_contra! k
  obtain ⟨n,l⟩ := cofinalStage k
  exact l.not_ge ((floor (forceStage n) (g (2*(n+1))).1).trans (Ordinal.le_iSup ν _))

theorem KeyPrices.lasts (a : KeyPrices o ν) (Q : Declared.Order) : KeyLasts o Q ↔ peak ν ≤ Q.otp := by
  letI := Q.full.wo
  constructor
  · intro h
    have b : peak ν ≤ Q.full.otp := by
      apply Ordinal.iSup_le
      intro n
      obtain ⟨i,c⟩ := h (15+n)
      exact ((a.law n Q i).mp c).trans (typein_lt_type Q.full.lt i).le
    have k : upper ≤ Q.otp := le_of_not_gt fun l => (R5KFairCheckpoint.full l).not_ge (a.high.trans b)
    have e := Ordinal.add_sub_cancel_of_le k
    have u : omega0 + upper = upper :=
      (isPrincipal_add_omega0_opow _).add_eq_right (mass_big.trans upper_big)
    apply b.trans
    apply (R5KFairLevels.padding Q).trans
    exact le_of_eq (by conv_lhs => rw [← e,← add_assoc,u,e])
  intro h n
  obtain ⟨i,e⟩ := typein_surj Q.full.lt ((a.strict n).trans_le (h.trans Q.bound))
  exact ⟨i,((a.law n Q i).mpr e.ge).lower (by omega)⟩

structure Split (o : OrderD) (μ ξ ν : ℕ → O) : Prop where
  both : Prices o μ
  old : Threshold o ξ
  keys : KeyPrices o ν
  each : ∀ n, μ n = max (ξ n) (ν n)

theorem split_prices (a : Prices o μ) (h : Lasts o P) : ∃ ξ ν, Split o μ ξ ν := by
  letI := P.full.wo
  obtain ⟨old,new⟩ := lasts_iff.mp h
  obtain ⟨ξ,t⟩ := R5KFairSpan.threshold old
  obtain ⟨ν,u⟩ := key_prices new
  refine ⟨ξ,ν,a,t,u,fun n => ?_⟩
  have iff (i) : μ n ≤ rank P i ↔ max (ξ n) (ν n) ≤ rank P i := by
    rw [← a.law,PairAt,u.law,t.law,max_le_iff,and_comm]
  have test (x y : O) (l : x < P.full.otp) (e : ∀ i, x ≤ rank P i → y ≤ rank P i) : y ≤ x := by
    obtain ⟨i,r⟩ := typein_surj P.full.lt l
    exact (e i r.ge).trans_eq r
  apply le_antisymm
  · apply test _ _ _ (fun i => (iff i).mpr)
    exact max_lt ((t.strict n).trans_le ((t.persistent _).mp old))
      ((u.strict n).trans_le (((u.lasts _).mp new).trans P.bound))
  exact test _ _ ((a.strict n).trans_le (((a.lasts _).mp h).trans P.bound)) (fun i => (iff i).mp)

namespace Split
variable (s : Split o μ ξ ν)
include s

theorem total : peak μ = max (peak ξ) (peak ν) := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n; rw [s.each]; exact max_le_max (Ordinal.le_iSup ξ _) (Ordinal.le_iSup ν _)
  exact max_le (Ordinal.iSup_le fun n => (le_max_left _ _).trans ((s.each n).ge.trans (Ordinal.le_iSup μ _)))
    (Ordinal.iSup_le fun n => (le_max_right _ _).trans ((s.each n).ge.trans (Ordinal.le_iSup μ _)))

theorem one_test : OneTest o ↔ target ≤ max (peak ξ) (peak ν) := by
  rw [← oneTest_iff,← s.total]
  constructor
  · intro h
    by_contra! l
    obtain ⟨Q,_,e⟩ := R5KFairBoundary.spectrum l
    exact noLasts h (e.trans_lt l) ((s.both.lasts _).mpr e.ge)
  intro h β l
  obtain ⟨Q,i,r,e⟩ := sourceAt l
  rw [← e]
  exact fromSource r fun k => (e.trans_lt (l.trans_le h)).not_ge ((s.both.both Q i).mp k)

theorem old_only (Q : Declared.Order) :
    (¬Repair o Q F ∧ ¬KeyLasts o Q) ↔ peak ξ ≤ Q.otp ∧ Q.otp < peak ν := by
  rw [original_iff s.old,s.keys.lasts,not_lt,not_le]

theorem new_only (Q : Declared.Order) :
    (Repair o Q F ∧ KeyLasts o Q) ↔ peak ν ≤ Q.otp ∧ Q.otp < peak ξ := by
  rw [original_iff s.old,s.keys.lasts,and_comm]

/-- A strict gap gives a real K source and a graph script throughout the
interval. With old < new, even the adaptive repair fails there. -/
theorem interval {α : O} (lo : min (peak ξ) (peak ν) ≤ α) (hi : α < peak μ)
    (small : α < target) : ∃ Q : Declared.Order, Thin.Bare.proves Schema.KNamed Q ∧ Q.otp = α ∧
      graph.Script o Q ∧ (∃ F, Essential Q F) ∧
      (∀ F, Repair o Q F ↔ peak ν < peak ξ) ∧ (KeyLasts o Q ↔ peak ν < peak ξ) := by
  obtain ⟨Q,p,e⟩ := R5KFairBoundary.spectrum small
  refine ⟨Q,p,e,s.both.below (e.trans_lt hi),source p,?_,?_⟩
  · intro F
    rw [original_iff s.old,e]
    rw [s.total] at hi
    rcases le_total (peak ν) (peak ξ) with l|l
    · rw [max_eq_left l] at hi; rw [min_eq_right l] at lo
      exact iff_of_true hi (lo.trans_lt hi)
    rw [min_eq_left l] at lo; exact iff_of_false lo.not_gt l.not_gt
  rw [s.keys.lasts,e]
  rw [s.total] at hi
  grind

end Split
end R5KFairRepair
