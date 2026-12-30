import R5BandCofinal
import R5PosUniformTotal

/-! 同一极限图控制由相邻普通种子界给出的全部有限下标。 -/
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 36000
noncomputable section
namespace R5Band
open IBLP IBLP.WF030 IBLP.Shift OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open R5Pos.Graph (total)
open R5Pos.UniformGraph (lastWord lastAddress last_path last_literal last_series)

theorem later : R (fromLimit 0 lastWord) < R high := by
  rw [last_literal]
  exact (rank_lt_iff last_path high_path).mpr (by decide +kernel)

theorem common : (⨆ n, R (fromLimit 0 (lastAddress n))) < R high ∧
    R5Pos.Uniform.laterNext (R nested) < R high ∧ R high < total ∧ R high < R OrdinalBridge.U := by
  rw [last_series.2.1,←last_series.2.2.1]
  exact ⟨later,later,before,bound.2.2.2.2⟩

end R5Band
