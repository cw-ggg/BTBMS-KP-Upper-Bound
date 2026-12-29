import OrdinalBridge.Refresh.Specific
import OrdinalBridge.Refresh.Words

/-! The lower, explicit Fair checkpoints remain cofinal, even after both
width compression and removal of blocks paid by the second 02. -/
set_option autoImplicit false
namespace OrdinalBridge.Deeper
open OmegaY.PTO Ordinal
open WeakRelay.LinkFair.Incoming WeakRelay.LinkFair.Refresh
open YNext.TreeBook (Frame)
open FairSeed (two two_bounds two_lt_omega seed_window jump jump_lt)
open IBLP.Shift (R J F)
open scoped Ordinal
noncomputable section

theorem gap (k : ℕ) : b (k+3) < jump (k+1) (b (k+3)) ∧
    jump (k+1) (b (k+3)) ≤ inner (k+2) ∧ inner (k+2) < jump (k+2) (inner (k+2)) ∧
    jump (k+2) (inner (k+2)) ≤ two (k+2) ∧ two (k+2) < b (k+4) := by
  obtain ⟨_,t,_,l⟩ := inner_window (k:=k+2) (by omega)
  have s := seed_window (k+2)
  exact ⟨jump_lt ..,l,jump_lt ..,(two_bounds _).2.2.2.2.1 _ t,s.2.1.trans s.2.2⟩

theorem third_gap : b 3 < Gap.Original.nextLimit (b 3) ∧
    Gap.Original.nextLimit (b 3) ≤ typein (Fair.Lt 3 0) 6557 ∧
    typein (Fair.Lt 3 0) 6557 < jump 2 (typein (Fair.Lt 3 0) 6557) ∧
    jump 2 (typein (Fair.Lt 3 0) 6557) ≤ two 2 ∧ two 2 < b 4 := gap 0

theorem strict : StrictMono (fun k => inner (k+2)) := by
  apply strictMono_nat_of_lt_succ
  intro k
  exact (inner_window (k:=k+2) (by omega)).2.1.trans
    ((gap k).2.2.2.2.trans (inner_window (k:=k+3) (by omega)).1)

theorem cofinal : omegaType = ⨆ k, inner (k+2) := by
  apply le_antisymm
  · rw [omegaType_eq]
    exact Ordinal.iSup_le_iff.mpr fun k =>
      ((b_strict (show k+1 < k+3 by omega)).trans (inner_window (k:=k+2) (by omega)).1).le.trans
        (Ordinal.le_iSup (fun j => inner (j+2)) k)
  exact Ordinal.iSup_le_iff.mpr fun k =>
    ((inner_window (k:=k+2) (by omega)).2.1.trans (two_lt_omega _)).le

theorem later (k : ℕ) : ∃ a : Point (game (k+2)), a.name = 6557 ∧ Fire a (WeakRelay.LinkFair.Incoming.origin (k+2)) := by
  have t : (WeakRelay.LinkFair.Incoming.origin (k+2)).name = 2 := (exists_two (game (k+2))).choose_spec
  apply point_step
  rw [t]
  exact (typein_lt_typein _).mp (inner_window (k:=k+2) (by omega)).2.1

def checkpoint (k : ℕ) := (later k).choose

theorem physical (k : ℕ) (q : Frame → ℕ) (c : Quota (game (k+2))) :
    c.height q (checkpoint k) = inner (k+2) := by
  have v : value (checkpoint k) = inner (k+2) := by
    rw [value,show (checkpoint k).name = 6557 from (later k).choose_spec.1]; rfl
  obtain ⟨l,_,h,_⟩ := inner_window (k:=k+2) (by omega)
  have e := (fixed_depth q _ (by rw [v];exact h)).trans v
  have t : R IBLP.B < inner (k+2) := by
    rw [YNext.two,←rank_calibration.2]
    exact (b_strict (by omega : 2 < k+3)).trans l
  exact (c.exact_height _ _ (t.trans_eq e.symm) (by rw [e];exact h)).trans e

theorem omega_refresh (q : ℕ → Frame → ℕ) (c : ∀ k, Quota (game (k+2))) :
    omegaType = ⨆ k, (c k).height (q k) (checkpoint k) := by
  simp_rw [physical];exact cofinal

theorem compare (q : ℕ → Frame → ℕ) (c : ∀ k, Quota (game (k+2))) :
    omegaType = R J ↔ ∀ k, ∃ m, (c k).height (q k) (checkpoint k) < R (F m) := by
  simp_rw [physical]
  constructor
  · intro h k
    exact (Upstream.lt_J_iff _).mp (((inner_window (k:=k+2) (by omega)).2.1.trans
      (two_lt_omega _)).trans_eq h)
  intro h
  refine le_antisymm ?_ YNext.Omega.J_upper
  rw [cofinal]
  exact Ordinal.iSup_le_iff.mpr fun k => ((Upstream.lt_J_iff _).mpr (h k)).le

#print axioms gap
#print axioms third_gap
#print axioms strict
#print axioms cofinal
#print axioms later
#print axioms physical
#print axioms omega_refresh
#print axioms compare
end
end OrdinalBridge.Deeper
