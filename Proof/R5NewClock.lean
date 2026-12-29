import R5NewClockTransfer
import R5TRExtraComplete
import R5IblpStations

/-! 每个原推导保留程序并严格落在 0302 之下。全谱这里只取弱界。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
namespace R5NewClock
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic OmegaY.PTO.Gap
open IBLP IBLP.Shift
open R5IblpStations (G Q)
open R5AdmissibleDomain (S sizeS B Program)
open R5TRExtraComplete (perSeed globalWO)

theorem strict {q : Declared.Order} (h : derives S q) : q.otp < R Q :=
  Joint.finite_recursive 0 q (transfer h)

theorem station {q : Declared.Order} (h : derives S q) :
    ∃ d, q.otp < R (G d) ∧ R (G d) ≤ R (expand Q d) ∧ R (expand Q d) < R Q := by
  obtain ⟨d,⟨l,_⟩,_⟩ := R5IblpStations.window _ (strict h)
  exact ⟨d,l,R5IblpStations.bounded d⟩

theorem each_seed (m : ℕ) : ∃ (q : Program m) (h : q.claim),
    derives (Tagged.T 1) (q.declared h) ∧ ∃ d,
      R5AdmissibleDomain.segmentType m (q.localWO h) < R (G d) ∧
      R (G d) ≤ R (expand Q d) ∧ R (expand Q d) < R Q := by
  obtain ⟨q,h⟩ := perSeed m
  refine ⟨q,h,transfer (q.derives_same h),?_⟩
  rw [q.exact_type h]
  exact station (q.derives_same h)

theorem spectrum : sizeS ≤ R Q :=
  Fragments.upper convention fun q h => (strict (q:=q) h).le

theorem ordinary : B globalWO ≤ sizeS ∧ sizeS ≤ R (op IBLP.D 2) :=
  ⟨perSeed.bound,spectrum⟩

theorem bound : @Ordinal.type BTBMS.Std BTBMS.Std.lt globalWO ≤ R (op IBLP.D 2) :=
  ordinary.1.trans ordinary.2

end R5NewClock
