import R5KFairOverflowDeep
set_option autoImplicit false
noncomputable section
namespace R5KFairOverflow.Deep
open R5KLowerGap Ordinal OmegaY.PTO.Gap
open R5KFairLevels (O Force)
open R5KFairCompile (OrderD)
open R5KLowerRestart.FairRun (graph)
open R5KFairCheckpoint (CheckPoint upper)
open R5KFairSpan (tower)

variable {α β : O} {b n : ℕ} {o : OrderD} {Q : Declared.Order}

theorem boost (h : Force (J b) α) (p : 0 < α) (l : β < α * cap) :
    ∃ n, β < α * credit n ∧ Force (J (b+(n+1))) (α * credit n) := by
  obtain ⟨x,a,k⟩ := ((isNormal_mul_right p).lt_iff_exists_lt (limit 3)).mp l
  obtain ⟨n,q⟩ := cofinal a
  exact ⟨n,k.trans ((isNormal_mul_right p).strictMono q),scale h p n⟩

theorem closed (h : α < cap) (l : β < cap) : α + β < cap :=
  (isPrincipal_add_omega0_opow cap (h.trans_eq (fix 3).symm) (l.trans_eq (fix 3).symm)).trans_eq (fix 3)

theorem epsSmall : eps < cap := thetaOne.symm.trans_lt (mono (by decide : 1 < 4))

/-- Padding is absorbed even with a non-principal initial credit. -/
theorem full (p : 0 < α) (h : Q.otp < α * cap) : Q.full.otp < α * cap := by
  obtain ⟨x,a,k⟩ := ((isNormal_mul_right p).lt_iff_exists_lt (limit 3)).mp h
  have unit : 1 ≤ α := by
    rw [← show Order.succ (0 : O) = 1 from zero_add _]; exact Order.succ_le_iff.mpr p
  have left : omega0 ≤ α * omega0 := by simpa using mul_le_mul_left unit omega0
  have t := (R5KFairLevels.padding Q).trans_lt (add_lt_add_of_le_of_lt left k)
  change Q.full.otp < α * omega0 + α * x at t
  rw [← mul_add] at t
  exact t.trans ((isNormal_mul_right p).strictMono (closed (omegaLt.trans epsSmall) a))

theorem amplifyForce (o : OrderD) (f : Force (J b) α) (p : 0 < α)
    (h : Q.otp < α * cap) : graph.Script o Q := by
  obtain ⟨_,l,r⟩ := boost f p (full p h)
  exact R5KFairLevels.scriptAt r l.le o

theorem amplify (t : CheckPoint o n α) (h : Q.otp < Order.succ α * cap) : graph.Script o Q :=
  amplifyForce o t.gain (bot_le.trans_lt (Order.lt_succ _)) h

theorem script (o : OrderD) (h : Q.otp < cap) : graph.Script o Q :=
  amplifyForce o R5KFairLevels.one one_pos (by simpa using h)

theorem scriptUpper (o : OrderD) (h : Q.otp ≤ upper) : graph.Script o Q :=
  script o (h.trans_lt (larger.trans epsSmall))

open OmegaY.PTO.Gap.Thin GapStudy.Separation OneY.PairPTO OneY.PairPTO.Calibration
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5KLogic R4Logic
open R5KFairLevels (O cut shrink)
open R5KFairCompile (OrderD)
open R5KFairSpan.Ceiling (Covered)

open R5KFairCheckpoint (CheckPoint Charge Both)

open R5KLowerRestart.FairRun (order fits)

theorem belowSeed : cap ≤ seedRank 5 := by
  have a : theta 1 ≤ seedRank 2 := thetaOne.trans_le (least (seed_fixed (by decide : 0 < 1)).le)
  have b : theta 2 ≤ seedRank 3 := nextLeast (a.trans_lt (seedRank_strict (by decide : 2 < 3)))
    (seed_fixed (by decide : 0 < 2))
  have c : theta 3 ≤ seedRank 4 := nextLeast (b.trans_lt (seedRank_strict (by decide : 3 < 4)))
    (seed_fixed (by decide : 0 < 3))
  exact nextLeast (c.trans_lt (seedRank_strict (by decide : 4 < 5))) (seed_fixed (by decide : 0 < 4))

theorem sourceOfType {α : O} (h : α ≤ cap) :
    ∃ Q : Declared.Order, Q.otp = α ∧ Bare.proves Schema.KNamed Q := by
  have high := (h.trans belowSeed).trans_lt (seedRank_strict (by decide : 5 < 6))
  have hn : 0 < 5 := by decide
  obtain ⟨m,lt⟩ : ∃ m, α < (Bare.tree hn m).otp := by
    by_contra! no
    exact high.not_ge ((Bare.tree_lub hn).2 (by rintro _ ⟨m,rfl⟩; exact no m))
  obtain ⟨A,ns,e,l⟩ := Bare.fast hn m
  obtain ⟨P,_,pr,k⟩ := Bare.guarded ns (Bare.lift_padded hn m e (Bare.local_tree 4 m))
  letI := P.wo
  obtain ⟨i,r⟩ := typein_surj P.lt (lt.trans_le (l.trans k))
  obtain ⟨Q,eq,g⟩ := cut P i
  exact ⟨Q,g.trans r,Schema.global_to_K (k := 4) (Bare.lift_proof (shrink pr eq))⟩

theorem sourceInterval {α : O} (lo : R5KFairCheckpoint.upper ≤ α) (hi : α < cap) :
    ∃ (Q : Declared.Order) (F : Set Formula) (d : Tree F false true [goal Q]) (m : ℕ),
      Q.otp = α ∧ Bare.proves Schema.KNamed Q ∧ F.Finite ∧ F ⊆ Source.theory ∧
      2 ≤ m ∧ d.height+1 < m ∧ d.cuts < m ∧ ¬Covered Q ∧ ∀ o : OrderD, graph.Script o Q := by
  obtain ⟨Q,e,p⟩ := sourceOfType hi.le
  obtain ⟨F,d,m,f,s,t,l,c⟩ := finite_budget (root_of_proof Q p)
  refine ⟨Q,F,d,m,e,p,f,s,t,l,c,?_,fun o => script o (e.trans_lt hi)⟩
  rw [R5KFairSpan.Ceiling.coverage,e]; exact (R5KFairCheckpoint.larger.le.trans lo).not_gt

theorem common (o : OrderD) : cap ≤ Graph.pos o graph.a := by
  apply le_of_not_gt
  intro l
  have s := (limit 3).succ_lt l
  obtain ⟨Q,e,_⟩ := sourceOfType s.le
  exact (Order.lt_succ _).not_ge (e.symm.trans_le (R5KFairLevels.read (script o (e.trans_lt s))))

theorem localBound (ac : Acc BTBMS.Std.lt tip) : cap < rho ac := by
  letI := order ac
  exact (common (order ac)).trans_lt ((typein_lt_type _ graph.a).trans_le (fits ac))

theorem ordinary (o : IsWellOrder BTBMS.Std BTBMS.Std.lt) :
    letI := o
    cap < typein BTBMS.Std.lt tip ∧ typein BTBMS.Std.lt tip < typein BTBMS.Std.lt fourth ∧
    typein BTBMS.Std.lt fourth < type BTBMS.Std.lt := by
  letI := o
  exact ⟨(localBound (o.wf.apply tip)).trans_eq (rank_eq o),
    (typein_lt_typein _).mpr star_lt,typein_lt_type _ fourth⟩

open R5KWorlds (rank)

/-- One actual K proof supplies all tests strictly below the cap. The price may vary. -/
theorem tests : ∃ P : Declared.Order, P.otp = cap ∧ Bare.proves Schema.KNamed P ∧
    ∀ α < cap, ∃ n i, rank P i = α ∧ ∀ o : OrderD, ¬Charge o (15+(n+1)) P i := by
  obtain ⟨P,e,pr⟩ := sourceOfType le_rfl
  refine ⟨P,e,pr,?_⟩
  intro α l
  letI := P.full.wo
  obtain ⟨i,r⟩ := typein_surj P.full.lt ((l.trans_eq e.symm).trans_le P.bound)
  obtain ⟨n,t⟩ := cofinal l
  exact ⟨n,i,r,fun _ a => t.not_ge ((R5KFairCheckpoint.floor (forceStage n) a).trans_eq r)⟩

theorem available (o : OrderD) {α : O} (l : α < cap) : ∃ n, CheckPoint o n α := by
  obtain ⟨P,_,pr,h⟩ := tests
  obtain ⟨n,i,r,a⟩ := h α l
  exact ⟨_,P,i,pr,r.ge,a o⟩

theorem high {o : OrderD} {Q : Declared.Order} {i : ℕ} (a : ∀ n, Charge o n Q i) :
    cap ≤ rank Q i := by
  by_contra! l
  obtain ⟨n,t⟩ := cofinal l
  exact t.not_ge (R5KFairCheckpoint.floor (forceStage n) (a _))

theorem boundary {o : OrderD} (no : ¬R5KFairCheckpoint.Cofinal o) :
    ∃ δ < R5KFairCheckpoint.target, cap ≤ δ ∧ δ ≤ Graph.pos o graph.a ∧
      (∀ Q i, Both o Q i ↔ δ ≤ rank Q i) ∧
      (∀ x < R5KFairCheckpoint.target, R5KFairCheckpoint.Reached o x ↔ x < δ) := by
  obtain ⟨δ,l,_,u,a,b,_⟩ := R5KFairCheckpoint.boundary no
  obtain ⟨Q,i,_,e⟩ := R5KFairCheckpoint.sourceAt l
  exact ⟨δ,l,(high (fun n => ((a Q i).mpr e.ge n).1)).trans_eq e,u,a,b⟩

#print axioms ordinary
#print axioms tests
#print axioms boundary
end R5KFairOverflow.Deep
