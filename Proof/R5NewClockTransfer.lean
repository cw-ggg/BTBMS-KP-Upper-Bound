import R5NewClockSolve
import Refutation.Reduction

/-! 在同一实际程序上转移全部 S 的良序推导。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
noncomputable section
namespace R5NewClock
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Arithmetic OmegaY.PTO.Gap
open R5AdmissibleDomain (S)

/-- 取工作域中的三类模型。原数域和全部程序谓词保持，任意原实数均可用于最后取最小。 -/
theorem reflect {q : Declared.Order} (h : derives S q) (M : Model) (m : Numeric M)
    (l : LevelCA M 1) : WO M q := by
  obtain ⟨a⟩ := Inner.lift_old m l
  obtain ⟨D,u,_,W,K,k⟩ := prepared_arithmetic a l
  obtain ⟨A⟩ := chooseFrame k
  obtain ⟨B⟩ := ground A
  exact A.wo_back k.schemas ((R5AdmissibleDomain.derives_iff q).mp h A.view B
    (scheme A B k.schemas) (hasW A B))

theorem transfer {q : Declared.Order} (h : derives S q) : derives (Tagged.T 1) q :=
  (level_WO 1 q).mpr (reflect h)

theorem minimum {q : Declared.Order} (h : derives S q) (M : Model) (m : Numeric M)
    (l : LevelCA M 1) : HasMin M q := (reflect h M m l).2

theorem prevent {q : Primitive.Presented} (h : derives S q.declared)
    (M : Model) (m : Numeric M) (l : LevelCA M 1) (ρ : Env M) :
    (Refutation.prevent q).eval ρ := Refutation.prevent_of (minimum h M m l) ρ

end R5NewClock
