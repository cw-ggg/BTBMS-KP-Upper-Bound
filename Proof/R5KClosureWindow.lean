import R5KClosure
import R5KStrictFinal

/-! On the original graph below 03011. -/
set_option autoImplicit false
namespace R5KClosure
open IBLP IBLP.Shift IBLP.WF030 OrdinalBridge OneY.PairPTO
open R5KAddress (κ)
open OmegaY.PTO Gap.Original

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def jStem := [3,0,1,1,2,0,0,0] ++ List.replicate 10 1

theorem j_routes : fromLimit 0 (jStem ++ [1]) = after J ∧
    fromLimit 0 (jStem ++ toPeak) = peak J := by cbv

theorem j_ranks : R (fromLimit 0 (jStem ++ [1])) = epsilonAbove (R J) ∧
    R (fromLimit 0 (jStem ++ toPeak)) = nextLimit (R J) := by
  rw [j_routes.1,j_routes.2]
  have path (w) : IBLP.Path D (fromLimit 0 (jStem ++ w)) := by
    change IBLP.Path D (run op D ([1,1,2,0,0,0] ++ List.replicate 10 1 ++ w))
    exact below_run (.here _) _
  exact ⟨after_eq (by decide) (j_routes.1 ▸ path [1]),peak_type (j_routes.2 ▸ path toPeak) (by decide)⟩

theorem W_jump : epsilonAbove omegaType < κ := jump R5KStrictFinal.strict

theorem original_window : R (fromLimit 0 [3,0,1,1,1]) <
    R (fromLimit 0 (jStem ++ [1])) ∧ R (fromLimit 0 (jStem ++ [1])) < κ ∧
    R (fromLimit 0 (jStem ++ toPeak)) ≤ κ := by
  have h := YNext.Omega.J_upper.trans_lt R5KStrictFinal.strict
  rw [j_ranks.1,j_ranks.2,show fromLimit 0 [3,0,1,1,1] = J from J_eq]
  exact ⟨epsilonAbove_lt _,jump h,(next_iff _).mp h⟩

#print axioms W_jump
#print axioms original_window
end R5KClosure
