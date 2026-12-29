import R5NewClockTarget
import R5NewClockReflection

/-! 原受检树的一级归纳与普通 BTBMS 全型的严格上界。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7500
noncomputable section
namespace R5NewClock
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Obj GapStudy.ThreeSort.Double OneY.PairPTO.ACA IBLP IBLP.Shift
open R5NewStation (tree tree_min)
open R5NewLogic (Minima)
open R5NewSyntax (program decodes)
open R5IblpStations (Q)
open R5AdmissibleDomain (B sizeS)
open R5TRExtraComplete (globalWO)

theorem tree_minima : Minima tree := fun M m l => (tree_min m).mpr (good M m l)

def first := R5NewLogic.index (program tree) (decodes tree) tree_minima

theorem first_support : Support first := support tree_minima

theorem strict_upper : B globalWO ≤ sizeS ∧ sizeS < R Q := strict_of_support first_support

theorem ordinary_strict : @Ordinal.type BTBMS.Std BTBMS.Std.lt globalWO < R (op IBLP.D 2) :=
  strict_upper.1.trans_lt strict_upper.2

/-- 首个反驳下标处没有起点，下一站相应的原版真子项已容纳受检树。 -/
theorem first_cut : ¬ R5TriUpper.start tree first ∧
    R5KTruthUpper.upperOrder.otp ≤ R (op Q (first + 2)) ∧ R (op Q (first + 2)) < R Q := by
  obtain ⟨_,_,_,s,h,j,k⟩ := first_support
  refine ⟨fun a => s.not_gt ((R5NewStation.tree_start _).mp a),?_,k⟩
  rw [R5KTruthUpper.order_exact,← Order.succ_eq_add_one]
  exact Order.succ_le_of_lt (h.trans_le j)

end R5NewClock
