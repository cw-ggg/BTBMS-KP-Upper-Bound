import JointNext.Integer
import KPLevels.Location
import YNext.OneYPositions
import OrdinalBridge.Cuts

/-!
Integer points of ordinary 1-Y, the TBMS interval, and a cofinality test
for weak ω-Y. The finite ranks in the last test can have different indices.
-/
set_option autoImplicit false

namespace OrdinalBridge.Upstream
open IBLP IBLP.WF030 IBLP.Shift
open OneY.PairPTO
open OmegaY.PTO.Gap.Thin

/-- The positive integer addresses, reindexed from `GapStudy.Joint.positive`.
Only `n > 0` is used. The first point is 01, and the rest use the literal op index. -/
def P (n : ℕ) : Diagram := GapStudy.Joint.positive (n - 1)

theorem P_one : P 1 = fromLimit 0 [1] := rfl

theorem P_ge_two (n : ℕ) (hn : 2 ≤ n) : P n = fromLimit 0 [2,n] := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2]
  rfl

/-- `YNext.integer` supplies the 01 endpoint. For `n ≥ 2` we use the
literal address theorem `GapStudy.Joint.at_integer`. -/
theorem at_integer (n : ℕ) (hn : 0 < n) :
    R (P n) = rho (seedWord (n+1)) ∧ (seedWord (n+1)).val.values = [1,n+2] ∧
    R (P n) = Bare.pto (Bare.minus n) ∧ R (P n) = Bare.pto (Bare.plus n) := by
  by_cases h : n = 1
  · subst n
    rw [P_one, from01, ← Bands.X0]
    obtain ⟨a,b,c,w⟩ := YNext.integer 0
    exact ⟨c,w,a,b⟩
  have k : 2 ≤ n := by omega
  have address : fromLimit 0 [2,n] = op IBLP.B n :=
    congrArg (fun X => op X n) from02
  rw [P_ge_two n k, address]
  exact GapStudy.Joint.at_integer n k

/-- The supremum of the integer points is the entire ordinary 1-Y order. -/
theorem oneY_sup : R (fromLimit 0 [2]) = Ordinal.type OneY.Numeric.GeneratedLt ∧
    R (fromLimit 0 [2]) = ⨆ d : ℕ, R (P (d+1)) := by
  rw [from02]
  exact ⟨YNext.two, YNext.Calibration.finite.1.trans
    (iSup_congr fun d => (at_integer (d+1) (Nat.succ_pos d)).2.2.1.symm)⟩

/-- Native TBMS is an epsilon number above 01. Its upper bound passes
through the weak two-block clock of `GapStudy.Joint`. -/
theorem tbms_window :
    R (run op IBLP.B (List.replicate 8 1)) ≤ Ordinal.type TBMS.PTO.Before ∧
    Ordinal.type TBMS.PTO.Before < R (fromLimit 0 [2,2]) := by
  constructor
  · rw [at01_rank, YNext.one]
    exact epsilonAbove_le TBMS.PTO.strict_bounds.1 TBMS.PTO.epsilon
  exact GapStudy.Joint.strict_window.2.2.1.trans GapStudy.Joint.two_clocks.2.1

/-- This computes the rank of the proposed address 021111111201.
No identification of that address with TBMS is assumed. -/
theorem tbms_peak : R (fromLimit 0 [2,1,1,1,1,1,1,1,2,0,1]) =
    OmegaY.PTO.Gap.Original.nextLimit (R (fromLimit 0 [1])) := by
  have address : fromLimit 0 [2,1,1,1,1,1,1,1,2,0,1] = peak four := by
    change run op (fromLimit 0 [2]) (List.replicate 7 1 ++ [2,0,1]) = _
    rw [from02]
    exact OrdinalBridge.tbms_candidate
  rw [address, from01]
  exact peak_seed 0

open OmegaY.PTO (b omegaType root rho_lt omegaType_eq b_strict)

theorem J_address : fromLimit 0 [3,0,1,1,1] = J := J_eq

/-- The weak-magma ω-Y rank and the conservative named presentation of K
used for well-ordering statements in `KPLevels.Location`. -/
theorem omega_window : R (fromLimit 0 [3,0,1,1,1]) ≤ omegaType ∧
    omegaType ≤ Bare.pto GapStudy.Separation.Schema.KNamed :=
  GapStudy.Separation.Schema.K_window.2

/-- Remove the offset of two in `J_sup` without discarding the first two terms. -/
theorem lt_J_iff (a : Ordinal.{0}) : a < R J ↔ ∃ m, a < R (F m) := by
  rw [J_sup, Ordinal.lt_iSup_iff]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n+2,h⟩
  rintro ⟨m,h⟩
  exact ⟨m,h.trans (F_mono (show m < m+2 by omega))⟩

theorem F_lt_J (m : ℕ) : R (F m) < R J :=
  (lt_J_iff _).mpr ⟨m+1,F_mono (Nat.lt_succ_self m)⟩

/-- Only cofinal domination is required, with `m` free to depend on `d`. -/
theorem omega_eq_iff : omegaType = R J ↔ ∀ d, ∃ m, b d < R (F m) := by
  constructor
  · intro e d
    exact (lt_J_iff _).mp ((rho_lt (root d)).trans_eq e)
  intro h
  refine le_antisymm ?_ YNext.Omega.J_upper
  rw [omegaType_eq]
  exact Ordinal.iSup_le_iff.mpr fun n => ((lt_J_iff _).mpr (h (n+1))).le

/-- The exact dual obstruction is a single seed bounding every `F m`. -/
theorem J_lt_omega_iff : R J < omegaType ↔ ∃ d, ∀ m, R (F m) ≤ b d := by
  constructor
  · intro h
    rw [omegaType_eq, Ordinal.lt_iSup_iff] at h
    obtain ⟨n,hn⟩ := h
    exact ⟨n+1,fun m => ((F_lt_J m).trans hn).le⟩
  rintro ⟨d,h⟩
  rw [J_sup]
  exact (Ordinal.iSup_le_iff.mpr fun n => h (n+2)).trans_lt (rho_lt (root d))

/-- One can also demand a strict bound, by increasing the seed index once. -/
theorem J_lt_omega_iff_strict : R J < omegaType ↔ ∃ d, ∀ m, R (F m) < b d := by
  rw [J_lt_omega_iff]
  constructor
  · rintro ⟨d,h⟩
    exact ⟨d+1,fun m => (h m).trans_lt (b_strict (Nat.lt_succ_self d))⟩
  rintro ⟨d,h⟩
  exact ⟨d,fun m => (h m).le⟩

#print axioms P_one
#print axioms P_ge_two
#print axioms at_integer
#print axioms oneY_sup
#print axioms tbms_window
#print axioms tbms_peak
#print axioms J_address
#print axioms omega_window
#print axioms lt_J_iff
#print axioms F_lt_J
#print axioms omega_eq_iff
#print axioms J_lt_omega_iff
#print axioms J_lt_omega_iff_strict
end OrdinalBridge.Upstream
