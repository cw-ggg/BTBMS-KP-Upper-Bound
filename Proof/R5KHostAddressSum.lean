import R5KHostAddressGuard

/-! 原 K 闭包程序的标准序型。每一级读真实认证数字，所有级合用一个坐标。 -/
set_option autoImplicit false
noncomputable section
namespace R5KHostAddress
open Ordinal OneY.PairPTO OneY.PairPTO.ACA Geo Calibration R5KClosure
open scoped Ordinal Classical
variable (B : Presentation)

def layers (n : ℕ) : Chart (tree (edge B n)) (width^[n+1] B.otp) := by
  induction n with
  | zero => exact guard (Chart.rank B.wo) (valid (edge B 0)) (fun _ p j h => sound B _ _ (p j h))
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact guard ih (valid (edge B (n+1))) (fun _ p i h => p i h)

def offset : ℕ → O := Nat.rec 0 (fun i t => t + width^[i+1] B.otp)

theorem offset_next (i : ℕ) : offset B (i+1) = offset B i + width^[i+1] B.otp := rfl

theorem offset_inc : Monotone (offset B) := monotone_nat_of_le_succ fun _ => le_self_add

theorem layer_bound (b : ω ≤ B.otp) (i : ℕ) : width^[i] B.otp < epsilonAbove B.otp := by
  induction i with
  | zero => exact epsilonAbove_lt _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact closed (epsilonAbove_fixed _) (b.trans_lt (epsilonAbove_lt _)) ih

theorem offset_bound (b : ω ≤ B.otp) (i : ℕ) : offset B i < epsilonAbove B.otp := by
  induction i with
  | zero => exact zero_le.trans_lt (epsilonAbove_lt _)
  | succ i ih =>
    have p := isPrincipal_add_omega0_opow (epsilonAbove B.otp)
    rw [epsilonAbove_fixed] at p
    exact p ih (layer_bound B b (i+1))

def tower (b : ω ≤ B.otp) : Chart (sum B) (epsilonAbove B.otp) := by
  let v := fun x => offset B (lab x) + (layers B (lab x)).loc x.unpair.2
  have k (x : ℕ) : v x < offset B (lab x + 1) := add_lt_add_right ((layers ..).bound _) _
  refine ⟨v,fun x => (k x).trans (offset_bound B b _),?_⟩
  intro x y l
  rcases l with l|⟨e,t⟩
  · exact (k x).trans_le ((offset_inc B l).trans le_self_add)
  unfold v
  rw [← e]
  exact add_lt_add_right ((layers ..).asc t) _

theorem exact_height (b : ω ≤ B.otp) : (whole B).otp = epsilonAbove B.otp :=
  le_antisymm ((tower B b).le (sum_order B)) (dominates B)

end R5KHostAddress
