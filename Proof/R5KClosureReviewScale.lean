import R5KClosureReviewGrowth

/-! 可用层序中的每段 ω^(n+1) 均支持一次第 n 级提升。 -/
set_option autoImplicit false
namespace R5KClosureReview
open OneY.PairPTO OneY.PairPTO.Calibration Ordinal R5KClosure OrdinalBridge
open scoped Ordinal
noncomputable section
variable (B C : Presentation)

abbrev pos (k : ℕ) := @typein ℕ C.lt C.wo k

theorem past {j k : ℕ} (h : pos C j < pos C k) : height B C j ≤ ceiling B C k := by
  letI := C.wo
  exact (isNormal_opow one_lt_omega0).strictMono.le_apply.trans
    (advance B C ((typein_lt_typein C.lt).mp h))

/-- 在上界层之前放置所有外部有限次迭代。 -/
theorem sequence {j k : ℕ} {d : Ordinal.{0}} (hd : 0 < d)
    (l : pos C j + d * ω ≤ pos C k) :
    ∃ f : ℕ → ℕ, f 0 = j ∧ (∀ n, pos C (f n) < pos C k) ∧
      ∀ n, pos C (f n) + d = pos C (f (n+1)) := by
  letI := C.wo
  have a (n : ℕ) := (add_lt_add_right (mul_lt_mul_of_pos_left (natCast_lt_omega0 n) hd)
    (pos C j)).trans_le l
  choose f hf using fun n => typein_surj C.lt ((a n).trans (typein_lt_type _ _))
  change ∀ n : ℕ, pos C (f n) = pos C j + d * n at hf
  refine ⟨f,?_,fun n => (hf n).trans_lt (a n),fun n => ?_⟩
  · apply (typein C.lt).toRelEmbedding.injective
    simpa using hf 0
  rw [hf,hf,Nat.cast_succ,mul_add_one,add_assoc]

theorem level_room (n : ℕ) {j k : ℕ} {x : Ordinal.{0}} (h : x < height B C j)
    (l : pos C j + ω ^ Order.succ (n : Ordinal) ≤ pos C k) :
    level n x ≤ ceiling B C k := by
  letI := C.wo
  induction n generalizing x j k with
  | zero =>
    rw [opow_succ,Nat.cast_zero,opow_zero] at l
    obtain ⟨f,e,u,w⟩ := sequence C zero_lt_one l
    change epsilonAbove x ≤ _
    apply nfp_le
    intro n
    refine le_trans ?_ (past B C (u n))
    induction n with
    | zero => rw [e];exact Order.succ_le_iff.mpr h
    | succ n ih =>
      have a := (lt_add_of_pos_right (pos C (f n)) zero_lt_one).trans_eq (w n)
      rw [Function.iterate_succ_apply']
      exact (opow_le_opow_right omega0_pos ih).trans
        ((advance B C ((typein_lt_typein C.lt).mp a)).trans (gap B C _).le)
  | succ n ih =>
    rw [opow_succ,Nat.cast_succ,← Order.succ_eq_add_one] at l
    obtain ⟨f,e,u,w⟩ := sequence C (opow_pos _ omega0_pos) l
    rw [level_succ]
    apply Ordinal.iSup_le
    intro m
    suffices (level n)^[m] x < height B C (f m) from this.le.trans (past B C (u m))
    induction m with
    | zero => rw [e];exact h
    | succ m a =>
      rw [Function.iterate_succ_apply']
      exact (ih a (w m).le).trans_lt (gap B C _)

theorem diagonal_room {j k : ℕ} {x : Ordinal.{0}} (h : x < height B C j)
    (l : pos C j + ω ^ ω ≤ pos C k) : diagonalRank x ≤ ceiling B C k := by
  rw [diagonal_sup]
  apply Ordinal.iSup_le
  intro n
  exact level_room B C n h ((add_le_add_right (opow_le_opow_right omega0_pos
    (Order.succ_le_iff.mpr (natCast_lt_omega0 n))) _).trans l)

theorem wide (x : Ordinal.{0}) : ω ^ ω < epsilonAbove x := by
  have m := (isNormal_opow one_lt_omega0.{0}).strictMono
  have o : 0 < epsilonAbove x := bot_le.trans_lt (epsilonAbove_lt x)
  have a : 1 < epsilonAbove x := by simpa only [opow_zero,epsilonAbove_fixed] using m o
  have b : ω < epsilonAbove x := by simpa only [opow_one,epsilonAbove_fixed] using m a
  simpa only [epsilonAbove_fixed] using m b

theorem fit {x : Ordinal.{0}} (h : x ≤ B.otp) (c : PrimrecRel C.lt)
    (large : ω ^ ω < C.otp) : diagonalRank x < (R5KClosureReview.program B C c).otp := by
  letI := C.wo
  obtain ⟨j,hj⟩ := typein_surj C.lt ((opow_pos _ omega0_pos).trans large)
  obtain ⟨k,hk⟩ := typein_surj C.lt large
  have v : pos C j + ω ^ ω ≤ pos C k := by unfold pos;rw [hj,hk,zero_add]
  exact ((diagonal_room B C (h.trans_lt (start B C j)) v).trans_lt (gap B C k)).trans_le
    (R5KClosureReview.block B C k).ordinal_type_le

end
end R5KClosureReview
