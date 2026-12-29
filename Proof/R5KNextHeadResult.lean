import R5KNextHeadRank
set_option autoImplicit false
noncomputable section
namespace R5KNextHead
open R5KLowerGap Ordinal OmegaY.PTO.Gap
open R5KFairOverflow (eps)
open R5KFairOverflow.Deep (cap)
open R5KFairLevels (O Force)
open R5KFairCompile (OrderD)
open R5KLowerRestart.FairRun (graph)
open R5KFairCheckpoint (CheckPoint Charge)

variable {α β : O} {b n : ℕ} {o : OrderD} {Q : Declared.Order}

theorem boost (h : Force (J b) α) (p : 0 < α) (l : β < α * bound) :
    ∃ n, β < α * amount n ∧ Force (J (b+(n+1))) (α * amount n) := by
  obtain ⟨x,a,k⟩ := ((isNormal_mul_right p).lt_iff_exists_lt
    (show Order.IsSuccLimit bound from limitE _)).mp l
  obtain ⟨n,q⟩ := cofinal a
  exact ⟨n,k.trans ((isNormal_mul_right p).strictMono q),scale h p n⟩

theorem principal (x : O) : IsPrincipal (· + ·) (E x) := by
  have a := isPrincipal_add_omega0_opow (E x)
  rwa [fixedE] at a

theorem full (p : 0 < α) (h : Q.otp < α * bound) : Q.full.otp < α * bound := by
  obtain ⟨x,a,k⟩ := ((isNormal_mul_right p).lt_iff_exists_lt
    (show Order.IsSuccLimit bound from limitE _)).mp h
  have unit : 1 ≤ α := by
    rw [← show Order.succ (0 : O) = 1 from zero_add _]; exact Order.succ_le_iff.mpr p
  have left : omega0 ≤ α * omega0 := by simpa using mul_le_mul_left unit omega0
  have t := (R5KFairLevels.padding Q).trans_lt (add_lt_add_of_le_of_lt left k)
  change Q.full.otp < α * omega0 + α * x at t
  rw [← mul_add] at t
  exact t.trans ((isNormal_mul_right p).strictMono (principal _ (large _) a))

theorem amplifyForce (o : OrderD) (f : Force (J b) α) (p : 0 < α)
    (h : Q.otp < α * bound) : graph.Script o Q := by
  obtain ⟨_,l,r⟩ := boost f p (full p h)
  exact R5KFairLevels.scriptAt r l.le o

theorem amplify (t : CheckPoint o n α) (h : Q.otp < Order.succ α * bound) : graph.Script o Q :=
  amplifyForce o t.gain (bot_le.trans_lt (Order.lt_succ _)) h

theorem script (o : OrderD) (h : Q.otp < bound) : graph.Script o Q :=
  amplifyForce o R5KFairLevels.one one_pos (by simpa using h)

theorem scriptAtFixed (o : OrderD) (h : Q.otp ≤ E eps) : graph.Script o Q := by
  apply R5KFairLevels.scriptAt endpoint _ o
  have a := (R5KFairLevels.padding Q).trans ((isNormal_add_right omega0).strictMono.monotone h)
  exact a.trans_eq ((principal eps).add_eq_right (large eps))

theorem scriptOld (o : OrderD) (h : Q.otp ≤ cap) : graph.Script o Q :=
  scriptAtFixed o (h.trans oldLt.le)

open R5KWorlds (rank)
theorem high {i : ℕ} (a : ∀ n, Charge o n Q i) : bound ≤ rank Q i := by
  by_contra! l
  obtain ⟨n,t⟩ := cofinal l
  exact t.not_ge (R5KFairCheckpoint.floor (stage n) (a _))

open OmegaY.PTO.Gap.Thin GapStudy.Separation

theorem oldSource : ∃ P : Declared.Order, P.otp = cap ∧ Bare.proves Schema.KNamed P ∧
    (∀ o : OrderD, graph.Script o P) ∧ ∀ i (o : OrderD), ¬Charge o 17 P i := by
  obtain ⟨P,e,h⟩ := R5KFairOverflow.Deep.sourceOfType (α:=cap) le_rfl
  refine ⟨P,e,h,fun o => scriptOld o e.le,?_⟩
  intro i o a
  have l := (R5KFairLevels.padding P).trans ((isNormal_add_right omega0).strictMono.monotone
    (e.trans_lt oldLt).le)
  letI := P.full.wo
  exact (typein_lt_type P.full.lt i).not_ge ((l.trans_eq ((principal eps).add_eq_right
    (large eps))).trans (R5KFairCheckpoint.floor endpoint a))
#print axioms script
#print axioms scriptOld
#print axioms oldSource
end R5KNextHead
