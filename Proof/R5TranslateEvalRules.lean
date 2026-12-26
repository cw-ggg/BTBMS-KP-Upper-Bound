import R5TranslateEvalTable
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateEval
open OneY.PairPTO OneY.PairPTO.ACA R5UpperTranslation R5UpperKB.Machine
open R5TranslateVerified (twice twice_zero twice_succ pr_twice plainProg Plain)
open Raw (PR PRPred Func Pred)
open Nat.Partrec (Code)
open scoped Classical
noncomputable section
local notation "M" => RawModel.standardModel
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
open R5TranslateLeaves (T B)

variable {t f : α} (h : R.S f ≤ t)

theorem small (k : ℕ) (l : k < 4) : parts R (num R k) = R.pair R.zero (num R k) := by
  induction k with
  | zero => rw [num]; exact iter_zero R ((T.lit 0).pair (T.lit 0)) advance R.zero
  | succ i ih => exact tick R _ _ i (ih (by omega)) (by omega)

theorem lessI (a b : α) : a < I R a b ∧ b < I R a b :=
  ⟨(lessJ R a b).1.trans (ltS R _),(lessJ R a b).2.trans (ltS R _)⟩
theorem lessC (a b : α) : a < C R a b ∧ b < C R a b :=
  ⟨(lessI R a b).1.trans (ltS R _),(lessI R a b).2.trans (ltS R _)⟩
theorem lessS (a : α) : a < S R a :=
  (smaller R _).trans ((ltS R _).trans ((ltS R _).trans (ltS R _)))

include h
theorem atom0 (x y : α) : Done R t (num R 0) (R.S f) x y ↔ x < R.S f ∧ y = R.zero := by
  rw [unfold_done R h]
  simp (disch:=decide) only [body,small R 0 (by decide),condV,R.left_pair,↓reduceIte,
    ok_inj,eq_comm (a:=y)]

theorem atom1 (x y : α) : Done R t (num R 1) (R.S f) x y ↔ x < R.S f ∧ y = R.S x := by
  rw [unfold_done R h]
  simp (disch:=decide) only [body,small R 1 (by decide),condV,R.left_pair,↓reduceIte,
    (R5TranslateLeaves.num_inj R).eq_iff,if_neg,ok_inj,eq_comm (a:=y)]

theorem atom2 (x y : α) : Done R t (num R 2) (R.S f) x y ↔ x < R.S f ∧ y = R.left x := by
  rw [unfold_done R h]
  simp (disch:=decide) only [body,small R 2 (by decide),condV,R.left_pair,↓reduceIte,
    (R5TranslateLeaves.num_inj R).eq_iff,if_neg,ok_inj,eq_comm (a:=y)]

theorem atom3 (x y : α) : Done R t (num R 3) (R.S f) x y ↔ x < R.S f ∧ y = R.right x := by
  rw [unfold_done R h]
  simp (disch:=decide) only [body,small R 3 (by decide),condV,R.left_pair,↓reduceIte,
    (R5TranslateLeaves.num_inj R).eq_iff,if_neg,ok_inj,eq_comm (a:=y)]

theorem pair (a b x y : α) : Done R t (J R a b) (R.S f) x y ↔ x < R.S f ∧ ∃ u v,
    Done R t a (R.S f) x u ∧ Done R t b (R.S f) x v ∧ y = R.pair u v := by
  rw [unfold_done R h]
  simp only [body,dJ,condV,R.left_pair,R.right_pair,nz,pred_step,↓reduceIte,
    now_eq R (lessJ R a b).1,now_eq R (lessJ R a b).2,bind_iff,ok_inj,Done]
  grind

theorem compose (a b x y : α) : Done R t (C R a b) (R.S f) x y ↔ x < R.S f ∧ ∃ u,
    Done R t b (R.S f) x u ∧ Done R t a (R.S f) u y := by
  rw [unfold_done R h]
  simp (disch:=decide) only [body,dC,condV,R.left_pair,R.right_pair,nz,pred_step,↓reduceIte,
    now_eq R (lessC R a b).1,now_eq R (lessC R a b).2,bind_iff,Done,
    (R5TranslateLeaves.num_inj R).eq_iff,if_neg]

theorem start (a b x y : α) : Done R t (I R a b) (R.S f) (R.pair x R.zero) y ↔
    R.pair x R.zero < R.S f ∧ Done R t a (R.S f) x y := by
  rw [unfold_done R h]
  simp (disch:=decide) only [body,dI,condV,R.left_pair,R.right_pair,nz,pred_step,↓reduceIte,
    now_eq R (lessI R a b).1,Done,(R5TranslateLeaves.num_inj R).eq_iff,if_neg]

theorem step (a b x i y : α) : Done R t (I R a b) (R.S f) (R.pair x (R.S i)) y ↔
    R.pair x (R.S i) < R.S f ∧ ∃ v, Done R t (I R a b) f (R.pair x i) v ∧
      Done R t b (R.S f) (R.pair x (R.pair i v)) y := by
  rw [unfold_done R h]
  simp (disch:=decide) only [body,dI,condV,R.left_pair,R.right_pair,nz,pred_step,↓reduceIte,
    now_eq R (lessI R a b).2,bind_iff,Done,(R5TranslateLeaves.num_inj R).eq_iff,if_neg]

theorem find (a x i y : α) : Done R t (S R a) (R.S f) (R.pair x i) y ↔
    R.pair x i < R.S f ∧ ∃ v, Done R t a (R.S f) (R.pair x i) v ∧
      (if v = R.zero then y = i else Done R t (S R a) f (R.pair x (R.S i)) y) := by
  rw [unfold_done R h]
  simp (disch:=decide) only [body,dS,condV,R.left_pair,R.right_pair,nz,pred_step,↓reduceIte,
    now_eq R (lessS R a),bind_iff,Done,(R5TranslateLeaves.num_inj R).eq_iff,if_neg]
  refine and_congr_right fun _ => exists_congr fun v => and_congr_right fun _ => ?_
  split <;> simp [ok_inj,eq_comm]

end
end R5TranslateEval
