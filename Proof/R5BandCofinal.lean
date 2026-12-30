import R5BandOrder
import R5PosEnumTotal

/-! 第七点的极限图与两族共同不动点的比较。 -/
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 36000
noncomputable section
namespace R5Band
open IBLP IBLP.WF030 IBLP.Shift OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open R5Pos.Graph (total)
open R5Pos.EnumGraph (last last_path last_eq last_series stagePath)
open R5Pos.Enum (laterD)

theorem higher : R (fromLimit 0 last) < R high := by
  rw [last_eq]
  exact (rank_lt_iff last_path high_path).mpr (by decide +kernel)

theorem uniform : (⨆ n, R (fromLimit 0 (stagePath n))) < R high ∧
    Ordinal.nfpFamily laterD (Order.succ (R nested)) < R high ∧
    R high < total ∧ R high < R OrdinalBridge.U := by
  rw [last_series.2.1,←last_series.2.2]
  exact ⟨higher,higher,before,bound.2.2.2.2⟩

end R5Band
