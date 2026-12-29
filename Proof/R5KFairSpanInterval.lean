import R5KFairSpanForce
set_option autoImplicit false
noncomputable section
namespace R5KFairSpan
open R5KFairLevels (O)
open R5KLowerGap R5KLowerRestart.FairRun
open R5KFairCompile (OrderD)
open Ordinal OmegaY.PTO.Gap

def bound := tower 5 omega0

theorem continuous (a : ℕ) : Order.IsNormal (tower a) := by
  induction a with
  | zero => exact Order.IsNormal.id
  | succ a ih => exact (isNormal_opow one_lt_omega0).comp ih

theorem cofinal {α : O} (h : α < bound) : ∃ n : ℕ, α < tower 5 ((n+1 : ℕ) : O) := by
  obtain ⟨r,m,k⟩ := ((continuous 5).lt_iff_exists_lt isSuccLimit_omega0).mp h
  obtain ⟨n,rfl⟩ := lt_omega0.mp m
  exact ⟨n,k.trans ((continuous 5).strictMono (Nat.cast_lt.mpr (Nat.lt_succ_self n)))⟩

theorem higher : R5KFairLevels.bound < bound := by
  have lt : omega0 < omega0 ^ omega0 := by
    simpa using (isNormal_opow one_lt_omega0).strictMono one_lt_omega0
  have k := lt.trans ((isNormal_opow one_lt_omega0).strictMono lt)
  exact (continuous 2).strictMono ((natCast_lt_omega0 5).trans
    (lt.trans ((isNormal_opow one_lt_omega0).strictMono k)))

theorem succLimit : Order.IsSuccLimit bound := by
  have h (a : ℕ) : Order.IsSuccLimit (tower a omega0) := by
    induction a with
    | zero => exact isSuccLimit_omega0
    | succ a ih => exact isSuccLimit_opow one_lt_omega0 ih
  exact h 5

theorem smallFull {Q : Declared.Order} (h : Q.otp < bound) : Q.full.otp < bound := by
  have lt : omega0 < omega0 ^ omega0 := by
    simpa using (isNormal_opow one_lt_omega0).strictMono one_lt_omega0
  have l := (lt.trans R5KFairLevels.higher).trans higher
  exact (R5KFairLevels.padding Q).trans_lt (isPrincipal_add_omega0_opow (tower 4 omega0) l h)

theorem script {Q : Declared.Order} (o : OrderD) (h : Q.otp < bound) : graph.Script o Q := by
  obtain ⟨n,t⟩ := cofinal (smallFull h)
  exact R5KFairLevels.scriptAt (stages n) t.le o

open OmegaY.PTO.Gap.Thin GapStudy.Separation OneY.PairPTO OneY.PairPTO.Calibration
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5KLogic R4Logic
open R5KFairLevels (cut shrink)

/-- Adapt the finite-width host construction to the entire lifted interval. -/
theorem host : ∃ P : Presentation, Bare.proves (Bare.minus 2) (Declared.ofFull P) ∧
    bound < P.otp := by
  have pos : (1 : O) ≤ seedRank 2 := by
    rw [← show Order.succ (0 : O) = 1 from zero_add _]
    exact Order.succ_le_iff.mpr (bot_le.trans_lt (seedRank_strict (by decide : 0 < 2)))
  have a := opow_le_opow_right omega0_pos pos
  rw [opow_one,seed_fixed (by decide : 0 < 1)] at a
  have close (n : ℕ) : tower n omega0 ≤ seedRank 2 := by
    induction n with
    | zero => exact a
    | succ n ih =>
      have b := opow_le_opow_right omega0_pos ih
      rwa [seed_fixed (by decide : 0 < 1)] at b
  have high : bound < seedRank 3 := (close 5).trans_lt (seedRank_strict (by decide : 2 < 3))
  have hn : 0 < 2 := by decide
  obtain ⟨m,lt⟩ : ∃ m, bound < (Bare.tree hn m).otp := by
    by_contra! no
    exact high.not_ge ((Bare.tree_lub hn).2 (by rintro _ ⟨m,rfl⟩; exact no m))
  obtain ⟨A,ns,e,l⟩ := Bare.fast hn m
  obtain ⟨P,_,pr,h⟩ := Bare.guarded ns (Bare.lift_padded hn m e (Bare.local_tree 1 m))
  exact ⟨P,pr,lt.trans_le (l.trans h)⟩

theorem sourceOfType {α : O} (h : α ≤ bound) :
    ∃ Q : Declared.Order, Q.otp = α ∧ Bare.proves Schema.KNamed Q := by
  obtain ⟨P,pr,l⟩ := host
  letI := P.wo
  obtain ⟨i,r⟩ := typein_surj P.lt (h.trans_lt l)
  obtain ⟨Q,e,g⟩ := cut P i
  exact ⟨Q,g.trans r,Schema.global_to_K (k := 1) (Bare.lift_proof (shrink pr e))⟩

theorem sourceInterval {α : O} (lo : R5KFairLevels.bound ≤ α) (hi : α < bound) :
    ∃ (Q : Declared.Order) (F : Set Formula) (d : Tree F false true [goal Q]) (m : ℕ),
      Q.otp = α ∧ Bare.proves Schema.KNamed Q ∧ F.Finite ∧ F ⊆ Source.theory ∧
      2 ≤ m ∧ d.height+1 < m ∧ d.cuts < m ∧ (∀ n, ¬R5KFairCompile.Levels Q n (fun _ => True)) ∧
      ∀ o : OrderD, graph.Script o Q := by
  obtain ⟨Q,e,p⟩ := sourceOfType hi.le
  obtain ⟨F,d,m,f,s,t,l,c⟩ := finite_budget (root_of_proof Q p)
  refine ⟨Q,F,d,m,e,p,f,s,t,l,c,?_,fun o => script o (e.trans_lt hi)⟩
  intro n part
  exact ((R5KFairLevels.higher.trans_le lo).trans_eq e.symm).not_ge ((R5KFairCompile.bounded part).trans
    (opow_le_opow_right omega0_pos (natCast_lt_omega0 n).le))

#print axioms sourceInterval
theorem larger : ∃ Q : Declared.Order, Bare.proves Schema.KNamed Q ∧ bound < Q.otp := by
  obtain ⟨P,pr,l⟩ := host
  exact ⟨_,Schema.global_to_K (k := 1) (Bare.lift_proof pr),l.trans_le (Declared.full_le P)⟩

theorem common (o : OrderD) : bound ≤ Graph.pos o graph.a := by
  apply le_of_not_gt
  intro l
  have s := succLimit.succ_lt l
  obtain ⟨Q,e,_⟩ := sourceOfType s.le
  exact (Order.lt_succ _).not_ge (e.symm.trans_le (R5KFairLevels.read (script o (e.trans_lt s))))

theorem localBound (ac : Acc BTBMS.Std.lt tip) : bound < rho ac := by
  letI := order ac
  exact (common (order ac)).trans_lt ((typein_lt_type _ graph.a).trans_le (fits ac))

theorem ordinary (o : IsWellOrder BTBMS.Std BTBMS.Std.lt) :
    letI := o
    bound < typein BTBMS.Std.lt tip ∧ typein BTBMS.Std.lt tip < typein BTBMS.Std.lt fourth ∧
    typein BTBMS.Std.lt fourth < type BTBMS.Std.lt := by
  letI := o
  exact ⟨(localBound (o.wf.apply tip)).trans_eq (rank_eq o),
    (typein_lt_typein _).mpr star_lt,typein_lt_type _ fourth⟩

#print axioms ordinary
end R5KFairSpan
