import R5KUpperPhysical
import BTBMS.Main
import R4ValidityConfig

/-! The literal standard cut of strict-bound, part 甲. -/
set_option autoImplicit false
namespace R5KLowerGap
open BTBMS BTBMS.Hier BTBMS.Descent R4Validity TBMS.Native TBMSY.BTBMS.NER
open QB.History.Phys
universe u

def price (u k : ℕ) : Forest := .node [
  [(u,.node [[(u+1,.empty)]])],
  [(u+1,.node [List.replicate k (u+2,.empty)])]]

def star : Forest := .node [[],[(0,price 1 6)],[(1,price 2 6)],[(2,price 3 3)]]

def address : List ℕ := [1, 2, 0, 2, 0, 0, 1, 2, 0, 0, 0, 0, 1, 1, 1, 2, 0, 2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 3, 1, 1, 0, 0, 1, 1, 0, 0, 2, 0, 2, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem raw : Raw.walk (Raw.limitChild 4) address = some (enc star) := by
  simp only [star,price,enc_node,List.map_cons,List.map_nil,R4Validity.col,cell,enc_empty,
    List.replicate_succ,List.replicate_zero]
  decide +kernel

theorem follow_raw (l : List ℕ) {e x : Forest} (h : IsStd e)
    (p : Raw.walk (enc e) l = some (enc x)) : follow e l = some x := by
  induction l generalizing e with
  | nil => exact congrArg some (enc_injective (Option.some.inj p))
  | cons i l ih =>
    rw [Raw.walk,fs_eq (Closure.std_inL h)] at p
    split at p
    · contradiction
    obtain ⟨z,m,k⟩ := Option.bind_eq_some_iff.mp p
    obtain ⟨y,a,rfl⟩ := Option.map_eq_some_iff.mp m
    exact Option.bind_eq_some_iff.mpr ⟨y,a,ih (.expand i h a) k⟩

theorem native : follow (seed 4) address = some star := by
  apply follow_raw _ (.seed 4)
  rw [enc_seed]; exact raw

theorem starStd : IsStd star := (show Reach (seed 4) star from ⟨address,native⟩).std (.seed 4)

theorem star_lt : star < seed 4 :=
  R5KUpper.reach_lt (.seed 4) (by decide) ⟨address,by decide,native⟩

end R5KLowerGap
