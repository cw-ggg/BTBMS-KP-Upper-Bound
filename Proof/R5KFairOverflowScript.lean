import R5KFairOverflowAnchor
set_option autoImplicit false
noncomputable section
namespace R5KFairOverflow
open R5KLowerGap Ordinal OmegaY.PTO.Gap
open R5KFairLevels (O Force)
open R5KFairCompile (OrderD)
open R5KLowerRestart.FairRun (graph)
open R5KFairCheckpoint (CheckPoint upper)
open R5KFairSpan (tower)

variable {α β : O} {b n : ℕ} {o : OrderD} {Q : Declared.Order}

theorem boost (h : Force (J b) α) (p : 0 < α) (l : β < α * bound) :
    ∃ n, β < α * height n ∧ Force (J (b+1+n)) (α * height n) := by
  obtain ⟨x,a,k⟩ := ((isNormal_mul_right p).lt_iff_exists_lt boundLim).mp l
  obtain ⟨n,q⟩ := cofinalHeight a
  exact ⟨n,k.trans ((isNormal_mul_right p).strictMono q),scaleHeight h p n⟩

theorem forceTop : Force top bound := by simpa using topHeight R5KFairLevels.one one_pos

/-- Padding is absorbed even with a non-principal initial credit. -/
theorem full (p : 0 < α) (h : Q.otp < α * bound) : Q.full.otp < α * bound := by
  obtain ⟨x,a,k⟩ := ((isNormal_mul_right p).lt_iff_exists_lt boundLim).mp h
  have unit : 1 ≤ α := by
    rw [← show Order.succ (0 : O) = 1 from zero_add _]; exact Order.succ_le_iff.mpr p
  have left : omega0 ≤ α * omega0 := by simpa using mul_le_mul_left unit omega0
  have t := (R5KFairLevels.padding Q).trans_lt (add_lt_add_of_le_of_lt left k)
  change Q.full.otp < α * omega0 + α * x at t
  rw [← mul_add] at t
  exact t.trans ((isNormal_mul_right p).strictMono (boundClosed (omegaLt.trans epsLt) a))

theorem amplifyForce (o : OrderD) (f : Force (J b) α) (p : 0 < α)
    (h : Q.otp < α * bound) : graph.Script o Q := by
  obtain ⟨_,l,r⟩ := boost f p (full p h)
  exact R5KFairLevels.scriptAt r l.le o

theorem amplify (t : CheckPoint o n α) (h : Q.otp < Order.succ α * bound) : graph.Script o Q :=
  amplifyForce o t.gain (bot_le.trans_lt (Order.lt_succ _)) h

theorem script (o : OrderD) (h : Q.otp < bound) : graph.Script o Q :=
  amplifyForce o R5KFairLevels.one one_pos (by simpa using h)

theorem scriptUpper (o : OrderD) (h : Q.otp ≤ upper) : graph.Script o Q :=
  script o (h.trans_lt (larger.trans epsLt))

#print axioms forceTop
#print axioms amplify
#print axioms scriptUpper
end R5KFairOverflow
