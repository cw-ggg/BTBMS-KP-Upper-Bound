import R5KIndexedHostReflection
import R5KNextHeadResult
import KPLevels.Location
import OneYTruth.OmegaPTO
set_option autoImplicit false
noncomputable section
namespace R5KIndexedHost
open Ordinal OneY.PairPTO OmegaY.PTO.Gap.Thin GapStudy.Separation
open R5KFairCheckpoint (target)
open R5KNextHead (E)

variable {x y : O}

theorem belowOmega : alpha < OmegaY.PTO.omegaType :=
  OmegaY.PTO.rank_calibration.2.symm.trans_lt (OmegaY.PTO.rho_lt (OmegaY.PTO.root 2))

theorem belowK : alpha < target := belowOmega.trans_le Schema.K_window.2.2

theorem zeroLt : 0 < alpha := bot_le.trans_lt (rho_lt_alpha (seedWord 0))

theorem levelLt (k : ℕ) (h : x < alpha) : level k x < alpha := by
  obtain ⟨y,a,b,f⟩ := common k h
  exact ((normal k).strictMono a).trans ((f k le_rfl).trans_lt b)

theorem nfpLt (k : ℕ) (h : x < alpha) : nfp (level k) x < alpha := by
  obtain ⟨y,a,b,f⟩ := common k h
  exact (nfp_le_fp (normal k).strictMono.monotone a.le (f k le_rfl).le).trans_lt b

theorem iterateLt (k n : ℕ) (h : x < alpha) : (level k)^[n] x < alpha := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact levelLt k ih

theorem omegaLt : omega0 < alpha := (R5KNextHead.large 0).trans (levelLt 1 zeroLt)

theorem addLt (h : x < alpha) (l : y < alpha) : x + y < alpha := by
  obtain ⟨z,a,b,f⟩ := common 0 (max_lt h l)
  have p := isPrincipal_add_omega0_opow z
  rw [show omega0 ^ z = z from f 0 le_rfl] at p
  exact (p (max_lt_iff.mp a).1 (max_lt_iff.mp a).2).trans b

theorem mulLt (h : x < alpha) (l : y < alpha) : x * y < alpha := by
  obtain ⟨z,a,b,f⟩ := common 0 (max_lt h l)
  have p := isPrincipal_mul_omega0_opow_opow z
  have e : omega0 ^ z = z := f 0 le_rfl
  rw [e,e] at p
  exact (p (max_lt_iff.mp a).1 (max_lt_iff.mp a).2).trans b

theorem opowLt (h : x < alpha) (l : y < alpha) : x ^ y < alpha := by
  have a : x ^ y ≤ (omega0 ^ x) ^ y := opow_le_opow_left _ (normal 0).strictMono.le_apply
  rw [← opow_mul] at a
  exact a.trans_lt (levelLt 0 (mulLt h l))

theorem succLt (h : x < alpha) : Order.succ x < alpha :=
  addLt h (one_lt_omega0.trans omegaLt)

theorem epsLt (h : x < alpha) : E x < alpha := levelLt 1 h

theorem nextLt : R5KNextHead.bound < alpha := by
  rw [R5KNextHead.boundEq,← R5KNextHead.finite 1]
  exact epsLt (epsLt ((natCast_lt_omega0 _).trans omegaLt))

def zeta := nfp E 0

theorem zetaLt : zeta < alpha := nfpLt 1 zeroLt

theorem stageLt (n : ℕ) (h : x < alpha) : E^[n] x < alpha := iterateLt 1 n h

theorem zetaPowLt (h : x < alpha) : zeta ^ x < alpha := opowLt zetaLt h

theorem nextZeta : R5KNextHead.bound < zeta := by
  have e : E zeta = zeta := nfp_fp R5KNextHead.normalE 0
  have w : omega0 < zeta := (R5KNextHead.large _).trans_eq e
  rw [R5KNextHead.boundEq,← R5KNextHead.finite 1]
  have g : ∀ a < zeta, E a < zeta := fun _ h => (R5KNextHead.normalE.strictMono h).trans_eq e
  exact g _ (g _ ((natCast_lt_omega0 _).trans w))

#print axioms belowK
#print axioms zetaPowLt
end R5KIndexedHost
