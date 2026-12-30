import R5PosIterWindow
import R5BandGraph

/-! 对同一底图的两种扩展作秩比较。 -/
set_option autoImplicit false
set_option maxHeartbeats 17000000
set_option maxRecDepth 32000
noncomputable section
namespace R5Band
open IBLP IBLP.WF030 IBLP.Shift OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open R5Pos.IterGraph (ladder)
open R5Pos.Graph (total)

theorem order : R (ladder nested) < R high := by
  have p : Path D (ladder nested) := by rw [←R5Pos.IterGraph.address];exact R5TriLower.via _
  exact (rank_lt_iff p high_path).mpr (by decide +kernel)

theorem strict : R5Pos.Iter.twiceLimit (R nested) < R high ∧ R high < total ∧
    R high < R OrdinalBridge.U :=
  ⟨R5Pos.IterGraph.low.2.1 ▸ order,before,bound.2.2.2.2⟩

end R5Band
