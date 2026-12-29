import R5KFairOverflowScript
import R5KFairCheckpoint
set_option autoImplicit false
noncomputable section
namespace R5KFairOverflow
open R5KLowerGap R5KLowerRestart.FairRun Ordinal OmegaY.PTO.Gap
open OmegaY.PTO.Gap.Thin GapStudy.Separation OneY.PairPTO OneY.PairPTO.Calibration
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5KLogic R4Logic
open R5KFairLevels (O cut shrink)
open R5KFairCompile (OrderD)
open R5KFairSpan.Ceiling (Covered)

open R5KFairCheckpoint (CheckPoint Charge Both)

theorem belowSeed : bound ≤ seedRank 3 := by
  have e : eps < seedRank 3 :=
    (least (seed_fixed (by decide : 0 < 1)).le).trans_lt (seedRank_strict (by decide : 2 < 3))
  have fix : omega0 ^ seedRank 3 = seedRank 3 := seed_fixed (by decide : 0 < 2)
  have step {a : O} (l : a < seedRank 3) : omega0 ^ a < seedRank 3 :=
    ((isNormal_opow one_lt_omega0).strictMono l).trans_eq fix
  have t := (isPrincipal_add_omega0_opow _ (e.trans_eq fix.symm) (e.trans_eq fix.symm)).trans_eq fix
  have u := step t
  rw [opow_add,fixed] at u
  exact (step (step (step u))).le

theorem sourceOfType {α : O} (h : α ≤ bound) :
    ∃ Q : Declared.Order, Q.otp = α ∧ Bare.proves Schema.KNamed Q := by
  have high := (h.trans belowSeed).trans_lt (seedRank_strict (by decide : 3 < 4))
  have hn : 0 < 3 := by decide
  obtain ⟨m,lt⟩ : ∃ m, α < (Bare.tree hn m).otp := by
    by_contra! no
    exact high.not_ge ((Bare.tree_lub hn).2 (by rintro _ ⟨m,rfl⟩; exact no m))
  obtain ⟨A,ns,e,l⟩ := Bare.fast hn m
  obtain ⟨P,_,pr,k⟩ := Bare.guarded ns (Bare.lift_padded hn m e (Bare.local_tree 2 m))
  letI := P.wo
  obtain ⟨i,r⟩ := typein_surj P.lt (lt.trans_le (l.trans k))
  obtain ⟨Q,eq,g⟩ := cut P i
  exact ⟨Q,g.trans r,Schema.global_to_K (k := 2) (Bare.lift_proof (shrink pr eq))⟩

theorem sourceInterval {α : O} (lo : R5KFairCheckpoint.upper ≤ α) (hi : α < bound) :
    ∃ (Q : Declared.Order) (F : Set Formula) (d : Tree F false true [goal Q]) (m : ℕ),
      Q.otp = α ∧ Bare.proves Schema.KNamed Q ∧ F.Finite ∧ F ⊆ Source.theory ∧
      2 ≤ m ∧ d.height+1 < m ∧ d.cuts < m ∧ ¬Covered Q ∧ ∀ o : OrderD, graph.Script o Q := by
  obtain ⟨Q,e,p⟩ := sourceOfType hi.le
  obtain ⟨F,d,m,f,s,t,l,c⟩ := finite_budget (root_of_proof Q p)
  refine ⟨Q,F,d,m,e,p,f,s,t,l,c,?_,fun o => script o (e.trans_lt hi)⟩
  rw [R5KFairSpan.Ceiling.coverage,e]; exact (R5KFairCheckpoint.larger.le.trans lo).not_gt

theorem common (o : OrderD) : bound ≤ Graph.pos o graph.a := by
  apply le_of_not_gt
  intro l
  have s := boundLim.succ_lt l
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

open R5KWorlds (rank)

/-- One actual K proof supplies all tests strictly below the bound. The price may vary. -/
theorem tests : ∃ P : Declared.Order, P.otp = bound ∧ Bare.proves Schema.KNamed P ∧
    ∀ α < bound, ∃ n i, rank P i = α ∧ ∀ o : OrderD, ¬Charge o (16+n) P i := by
  obtain ⟨P,e,pr⟩ := sourceOfType le_rfl
  refine ⟨P,e,pr,?_⟩
  intro α l
  letI := P.full.wo
  obtain ⟨i,r⟩ := typein_surj P.full.lt ((l.trans_eq e.symm).trans_le P.bound)
  obtain ⟨n,t⟩ := cofinalHeight l
  exact ⟨n,i,r,fun _ a => t.not_ge ((R5KFairCheckpoint.floor (forceHeight n) a).trans_eq r)⟩

theorem available (o : OrderD) {α : O} (l : α < bound) : ∃ n, CheckPoint o n α := by
  obtain ⟨P,_,pr,h⟩ := tests
  obtain ⟨n,i,r,a⟩ := h α l
  exact ⟨_,P,i,pr,r.ge,a o⟩

theorem high {o : OrderD} {Q : Declared.Order} {i : ℕ} (a : ∀ n, Charge o n Q i) :
    bound ≤ rank Q i := by
  by_contra! l
  obtain ⟨n,t⟩ := cofinalHeight l
  exact t.not_ge (R5KFairCheckpoint.floor (forceHeight n) (a _))

theorem boundary {o : OrderD} (no : ¬R5KFairCheckpoint.Cofinal o) :
    ∃ δ < R5KFairCheckpoint.target, bound ≤ δ ∧ δ ≤ Graph.pos o graph.a ∧
      (∀ Q i, Both o Q i ↔ δ ≤ rank Q i) ∧
      (∀ x < R5KFairCheckpoint.target, R5KFairCheckpoint.Reached o x ↔ x < δ) := by
  obtain ⟨δ,l,_,u,a,b,_⟩ := R5KFairCheckpoint.boundary no
  obtain ⟨Q,i,_,e⟩ := R5KFairCheckpoint.sourceAt l
  exact ⟨δ,l,(high (fun n => ((a Q i).mpr e.ge n).1)).trans_eq e,u,a,b⟩

#print axioms ordinary
#print axioms tests
#print axioms boundary
end R5KFairOverflow
