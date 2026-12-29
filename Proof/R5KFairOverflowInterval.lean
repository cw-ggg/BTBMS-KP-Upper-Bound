import R5KFairOverflowForce
set_option autoImplicit false
noncomputable section
namespace R5KFairOverflow
open R5KLowerGap Ordinal OmegaY.PTO.Gap
open R5KFairLevels (O Force)
open R5KFairCompile (OrderD)
open R5KLowerRestart.FairRun (graph)
open R5KFairCheckpoint (CheckPoint upper mass)
open R5KFairSpan (tower)

variable {α β : O} {b n : ℕ} {o : OrderD} {Q : Declared.Order}

noncomputable def eps : O := nfp (fun a => omega0 ^ a) 0

theorem fixed : omega0 ^ eps = eps := nfp_fp (isNormal_opow one_lt_omega0) 0

theorem least (h : omega0 ^ α ≤ α) : eps ≤ α :=
  nfp_le_fp (isNormal_opow one_lt_omega0).strictMono.monotone bot_le h

theorem iter (n : ℕ) : tower n 0 = (fun a : O => omega0 ^ a)^[n] 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tower,Function.iterate_succ_apply',ih]

theorem increasing : StrictMono (fun n => tower n 0) := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n with
  | zero => exact opow_pos _ omega0_pos
  | succ n ih => exact (isNormal_opow one_lt_omega0).strictMono ih

theorem towerLt (n : ℕ) : tower n 0 < eps := by
  rw [iter]; exact iterate_lt_nfp (isNormal_opow one_lt_omega0).strictMono (opow_pos _ omega0_pos) n

theorem stageLt (n : ℕ) : stage n < eps := towerLt (n+1+4)

theorem cofinalStage (l : α < eps) : ∃ n, α < stage n := by
  obtain ⟨n,h⟩ := lt_nfp_iff.mp l
  rw [← iter] at h
  exact ⟨n,h.trans (increasing (show n < n+1+4 by omega))⟩

theorem lim : Order.IsSuccLimit eps := by
  refine Ordinal.isSuccLimit_iff.mpr ⟨(towerLt 0).ne',Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
  intro x lt
  obtain ⟨n,h⟩ := cofinalStage lt
  exact (Order.succ_le_iff.mpr h).trans_lt (stageLt n)

theorem omegaLt : omega0 < eps := by simpa [tower] using towerLt 2

theorem larger : upper < eps := by
  have bump {x : O} (l : x < eps) : omega0 ^ x < eps :=
    ((isNormal_opow one_lt_omega0).strictMono l).trans_eq fixed
  rw [upper,mass,← opow_succ]
  exact bump (bump (bump (bump (bump (lim.succ_lt omegaLt)))))

end R5KFairOverflow
