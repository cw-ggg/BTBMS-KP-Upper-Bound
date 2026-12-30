import R5BandSeries

/-! 在十九行图上重复连接第七点，取全部重复次数的共同界。 -/
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 32000
noncomputable section
namespace R5Band
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi
open OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open R5KBandsIterate (ord pos endpoint Θ A)

def high := latch nested [link 7 20]
def word := suffix.dropLast ++ [2,0,0,0,0] ++ List.replicate 5 1 ++ [2] ++ List.replicate 17 0 ++ [1]

theorem address : fromLimit 0 (R5TriLower.stem ++ word) = high := by
  let v := suffix.dropLast ++ [2,0,0,0,0] ++ List.replicate 5 1
  have h : fromLimit 0 (R5TriLower.stem ++ v) = nested ++ [⟨2,[0,1,7,20],[]⟩] := by cbv
  rw [show R5TriLower.stem ++ word = (R5TriLower.stem ++ v) ++ ([2] ++ List.replicate 17 0 ++ [1]) by rfl]
  unfold fromLimit run at h ⊢
  rw [List.foldl_append,h];cbv

theorem high_path : Path D high := address ▸ R5TriLower.via _

theorem stage_eq (n : ℕ) : series nested [link 7 20] n = front (stages n) J := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change _ = front (wrap (stages n)) J
    rw [series,wrapped,latch]
    have z : (J ++ (stages n).body J.length).length = 19+n := by
      change (front (stages n) J).length = _
      rw [←ih,series_len,show nested.length = 19 from rfl, List.length_singleton,mul_one]
    rw [z,ih]
    change _ = _ ++ [link 7 (19+n+1)]
    simp only [tile,slide,pushLine,List.map_cons,List.map_nil,List.length_singleton,mul_one,
      link,show nested.length=19 by rfl,if_pos (by decide : 7 < 19+1),if_neg (by decide : ¬ 20 < 19+1)]
    rw [show 20+n=19+n+1 by omega];rfl

theorem child (i : ℕ) : op high (i+2) = front (stages (i+2)) J :=
  (full_latch high_path i).trans (stage_eq _)

theorem below : R high ≤ Θ := by
  rw [high,limit_latch high_path]
  apply Ordinal.iSup_le
  intro i
  have t := stepped high_path (i+2)
  rw [stage_eq] at t ⊢
  exact ((floor_bound _ t).trans (R5KGraphCeiling.below ord _)).le
end R5Band
