import R5BandLimit
import R5PosDeepGraph

/-! 二十一行图的两侧比较及严格余量。 -/
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
noncomputable section
namespace R5Band
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open R5KBandsIterate (Θ A)
open R5Pos.Graph (total)

theorem above : R (peak nested) < R high := by
  exact (rank_lt_iff R5Pos.DeepGraph.peak_path high_path).mpr (by decide +kernel)

theorem bound : R (peak nested) < R high ∧ R high ≤ Θ ∧ Θ < A ∧ A < total ∧ R high < R OrdinalBridge.U := by
  letI := R5TRExtraComplete.globalWO
  obtain ⟨_,_,_,_,_,u,s,t⟩ := result
  exact ⟨above,below,u,s.trans t,(rank_lt_iff high_path R5Pos.Window.u_path).mpr (by decide +kernel)⟩

theorem before : R high < total := below.trans_lt (bound.2.2.1.trans bound.2.2.2.1)

#print axioms bound
end R5Band
