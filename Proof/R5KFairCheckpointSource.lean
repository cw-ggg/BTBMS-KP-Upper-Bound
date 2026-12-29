import R5KFairCheckpointInterval
set_option autoImplicit false
noncomputable section
namespace R5KFairCheckpoint
open R5KLowerGap R5KLowerRestart.FairRun Ordinal OmegaY.PTO.Gap
open OmegaY.PTO.Gap.Thin GapStudy.Separation OneY.PairPTO OneY.PairPTO.Calibration
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5KLogic R4Logic
open R5KFairLevels (O cut shrink)
open R5KFairCompile (OrderD)
open R5KFairSpan (tower bound)
open R5KFairSpan.Ceiling (Covered)

theorem succLimit : Order.IsSuccLimit upper := by
  have a := isSuccLimit_mul_right (show 0 < mass from opow_pos _ omega0_pos) isSuccLimit_omega0
  exact isSuccLimit_opow one_lt_omega0 (isSuccLimit_opow one_lt_omega0
    (isSuccLimit_opow one_lt_omega0 (isSuccLimit_opow one_lt_omega0 a)))

theorem belowSeed : upper ≤ seedRank 2 := by
  have pos : (1 : O) ≤ seedRank 2 := by
    rw [← show Order.succ (0 : O) = 1 from zero_add _]
    exact Order.succ_le_iff.mpr (bot_le.trans_lt (seedRank_strict (by decide : 0 < 2)))
  have step {a : O} (h : a ≤ seedRank 2) : omega0 ^ a ≤ seedRank 2 := by
    have b := opow_le_opow_right omega0_pos h
    rwa [seed_fixed (by decide : 0 < 1)] at b
  have low : omega0 ≤ seedRank 2 := by simpa using step pos
  have x : mass * omega0 ≤ seedRank 2 := by
    rw [mass,← opow_succ]
    apply step
    have t : omega0 < mass := by simpa using (isNormal_opow one_lt_omega0).strictMono one_lt_omega0
    exact (Order.succ_le_iff.mpr t).trans (step low)
  exact step (step (step (step x)))

theorem sourceOfType {α : O} (h : α ≤ upper) :
    ∃ Q : Declared.Order, Q.otp = α ∧ Bare.proves Schema.KNamed Q := by
  have high := (h.trans belowSeed).trans_lt (seedRank_strict (by decide : 2 < 3))
  have hn : 0 < 2 := by decide
  obtain ⟨m,lt⟩ : ∃ m, α < (Bare.tree hn m).otp := by
    by_contra! no
    exact high.not_ge ((Bare.tree_lub hn).2 (by rintro _ ⟨m,rfl⟩; exact no m))
  obtain ⟨A,ns,e,l⟩ := Bare.fast hn m
  obtain ⟨P,_,pr,k⟩ := Bare.guarded ns (Bare.lift_padded hn m e (Bare.local_tree 1 m))
  letI := P.wo
  obtain ⟨i,r⟩ := typein_surj P.lt (lt.trans_le (l.trans k))
  obtain ⟨Q,eq,g⟩ := cut P i
  exact ⟨Q,g.trans r,Schema.global_to_K (k := 1) (Bare.lift_proof (shrink pr eq))⟩

theorem sourceInterval {α : O} (lo : bound ≤ α) (hi : α < upper) :
    ∃ (Q : Declared.Order) (F : Set Formula) (d : Tree F false true [goal Q]) (m : ℕ),
      Q.otp = α ∧ Bare.proves Schema.KNamed Q ∧ F.Finite ∧ F ⊆ Source.theory ∧
      2 ≤ m ∧ d.height+1 < m ∧ d.cuts < m ∧ ¬Covered Q ∧ ∀ o : OrderD, graph.Script o Q := by
  obtain ⟨Q,e,p⟩ := sourceOfType hi.le
  obtain ⟨F,d,m,f,s,t,l,c⟩ := finite_budget (root_of_proof Q p)
  refine ⟨Q,F,d,m,e,p,f,s,t,l,c,?_,fun o => script o (e.trans_lt hi)⟩
  rw [R5KFairSpan.Ceiling.coverage,e]; exact lo.not_gt
theorem common (o : OrderD) : upper ≤ Graph.pos o graph.a := by
  apply le_of_not_gt
  intro l
  have s := succLimit.succ_lt l
  obtain ⟨Q,e,_⟩ := sourceOfType s.le
  exact (Order.lt_succ _).not_ge (e.symm.trans_le (R5KFairLevels.read (script o (e.trans_lt s))))

theorem localBound (ac : Acc BTBMS.Std.lt tip) : upper < rho ac := by
  letI := order ac
  exact (common (order ac)).trans_lt ((typein_lt_type _ graph.a).trans_le (fits ac))

theorem ordinary (o : IsWellOrder BTBMS.Std BTBMS.Std.lt) :
    letI := o
    upper < typein BTBMS.Std.lt tip ∧ typein BTBMS.Std.lt tip < typein BTBMS.Std.lt fourth ∧
    typein BTBMS.Std.lt fourth < type BTBMS.Std.lt := by
  letI := o
  exact ⟨(localBound (o.wf.apply tip)).trans_eq (rank_eq o),
    (typein_lt_typein _).mpr star_lt,typein_lt_type _ fourth⟩

#print axioms ordinary
end R5KFairCheckpoint
