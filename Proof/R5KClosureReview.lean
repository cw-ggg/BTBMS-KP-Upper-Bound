import R5KClosureReviewScale

/-! 从实际 K 谱提取单份呈示，并给出全称谱判据。 -/
set_option autoImplicit false
namespace R5KClosureReview
open OneY.PairPTO OneY.PairPTO.Calibration OrdinalBridge OmegaY.PTO Gap Thin Original
open GapStudy.Separation.Schema
open R5KAddress (κ)

/-- 一个实际可证程序同时越过有限层和它们的上确界。 -/
theorem witness (Q : Declared.Order) (p : Bare.proves KNamed Q) :
    ∃ T : Presentation, NoSearch T.index ∧ Bare.proves KNamed (Declared.ofFull T) ∧
      ∀ x : Ordinal.{0}, x ≤ Q.otp → diagonalRank x < T.otp := by
  obtain ⟨T,r,q,h⟩ := protected_sum Q Q p p
  exact ⟨T,r,q,fun _ l => (fit Q.full (R5KClosure.whole Q.full) (l.trans Q.bound)
    (R5KClosure.sum_pr Q.full) ((wide _).trans_le (R5KClosure.dominates _))).trans h⟩

theorem above {x : Ordinal.{0}} (l : x < κ) :
    ∃ T : Presentation, NoSearch T.index ∧ Bare.proves KNamed (Declared.ofFull T) ∧
      diagonalRank x < T.otp := by
  obtain ⟨_,⟨Q,p,rfl⟩,t⟩ := (lt_csSup_iff' (Bare.bounded KNamed)).mp l
  obtain ⟨T,r,q,h⟩ := witness Q p
  exact ⟨T,r,q,h _ t.le⟩

theorem diagonal_jump {x : Ordinal.{0}} (l : x < κ) : diagonalRank x < κ := by
  obtain ⟨T,_,p,t⟩ := above l
  exact t.trans_le ((Declared.full_le T).trans (Bare.otp_le p))

theorem next_lt (x : Ordinal.{0}) : nextLimit x < diagonalRank x := by
  rw [←level_one,diagonal_sup]
  apply Ordinal.lt_iSup_iff.mpr
  refine ⟨2,?_⟩
  rw [level_succ 1]
  exact Ordinal.lt_iSup_iff.mpr ⟨2,level_increases 1 (level 1 x)⟩

theorem next_jump {x : Ordinal.{0}} (l : x < κ) : nextLimit x < κ :=
  (next_lt x).trans (diagonal_jump l)

theorem W_witness : ∃ T : Presentation, NoSearch T.index ∧ Bare.proves KNamed (Declared.ofFull T) ∧
    nextLimit omegaType < T.otp ∧ diagonalRank omegaType < T.otp := by
  obtain ⟨T,r,p,h⟩ := above R5KStrictFinal.strict
  exact ⟨T,r,p,(next_lt _).trans h,h⟩

theorem strict_spectrum {Q : Declared.Order} (p : Bare.proves KNamed Q) : diagonalRank Q.otp < κ := by
  obtain ⟨T,_,q,h⟩ := witness Q p
  exact (h _ le_rfl).trans_le ((Declared.full_le T).trans (Bare.otp_le q))

theorem grows (x : Ordinal.{0}) : x < diagonalRank x := by
  have t := level_increases 1 x
  rw [level_one] at t
  exact t.trans (next_lt x)

theorem spectrum_bound (α : Ordinal.{0}) : κ ≤ α ↔
    ∀ Q, Bare.proves KNamed Q → diagonalRank Q.otp < α := by
  refine ⟨fun h _ q => (strict_spectrum q).trans_le h,fun h => Bare.pto_le ?_⟩
  exact fun Q p => ((grows Q.otp).trans (h Q p)).le

theorem diagonal_iff (x : Ordinal.{0}) : x < κ ↔ diagonalRank x < κ :=
  ⟨diagonal_jump,fun l => (grows x).trans l⟩

#print axioms witness
#print axioms W_witness
#print axioms spectrum_bound
end R5KClosureReview
