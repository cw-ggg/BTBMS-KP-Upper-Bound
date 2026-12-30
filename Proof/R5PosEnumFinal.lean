import R5PosEnumRepeat
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 10000000
noncomputable section
namespace R5Pos.EnumGraph
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO
open OrdinalBridge.TbmsLower.Beyond (triad triadBrick triad_eq cap Brick Bounded Starts Valid bound_next block_fp)
open scoped Ordinal
open R5Pos.Enum (Base omegaBase familyD)
variable {V X Y : Diagram} {m : List Diagram} {a θ : Ordinal.{0}} {F : Base} {b : Brick}

open OrdinalBridge OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open R5Pos.Graph (total)
open R5TRExtraComplete (globalWO)
open R5Pos.Enum (later laterD)

def last := turn ++ [1,1,2]
def stagePath (n : ℕ) := last ++ [n+2]

theorem repeat_eq (V : Diagram) : repeatPair omegaBrick V = top omegaBrick V ++
    [⟨1,[V.length+5,V.length+7],[]⟩] := by
  simp [repeatPair,tilePair,omegaBrick,top,trunk,floor,block,pair,TbmsLower.Beyond.row,latch,link,triad,Nat.add_assoc]

theorem last_eq : fromLimit 0 last = repeatPair omegaBrick nested := by
  have e : floor omegaBrick nested = limit nested := omega_eq nested
  rw [last,more,repeat_eq,top,trunk,e,limit_eq];cbv

theorem last_path : Path D (repeatPair omegaBrick nested) := by rw [←last_eq];exact R5TriLower.via _

theorem stage_eq (n : ℕ) : fromLimit 0 (stagePath n) = repeatGraph omegaBrick nested (n+2) := by
  rw [←repeat_series,←full_latch last_path,←show repeatPair omegaBrick nested =
    latch (nested ++ omegaBrick.part nested) (tilePair omegaBrick nested) from rfl,←last_eq]
  simp [stagePath,fromLimit,run,List.foldl_append]

theorem stage_price (n : ℕ) : R (fromLimit 0 (stagePath n)) = price (later (n+1)) (R nested) := by
  rw [stage_eq];exact repeated_rank (f:=later) match_omega (fun _ => rfl) (by decide) (repeated last_path n)

theorem last_price (v : 0 < V.length) (p : Path D (repeatPair omegaBrick V)) :
    R (repeatPair omegaBrick V) = nfpFamily laterD (Order.succ (R V)) :=
  repeat_rank (f:=later) match_omega (fun _ => rfl) v p

theorem last_gap (v : 0 < V.length) (p : Path D (repeatPair omegaBrick V)) :
    R V < total ↔ R (repeatPair omegaBrick V) < total := by
  rw [last_price v p]
  exact ⟨Enum.later_strict globalWO,fun h => (Order.succ_le_iff.mp (le_nfpFamily _ _)).trans h⟩

theorem last_series : StrictMono (fun n => R (fromLimit 0 (stagePath n))) ∧
    (⨆ n, R (fromLimit 0 (stagePath n))) = R (fromLimit 0 last) ∧
    R (fromLimit 0 last) = nfpFamily laterD (Order.succ (R nested)) := by
  simp only [stage_eq,last_eq]
  exact ⟨repeated_rising last_path,(repeated_sup last_path).symm,last_price (by decide) last_path⟩

theorem last_bounds (n : ℕ) : R (fromLimit 0 high) < R (fromLimit 0 (stagePath n)) ∧
    R (fromLimit 0 (stagePath n)) < R (fromLimit 0 last) ∧
    R (fromLimit 0 last) < total ∧ R (fromLimit 0 last) < R OrdinalBridge.U := by
  rw [last_eq]
  have lo : R nested < total := (gap (by decide) path).mpr (literal ▸ (bounds 0).2.2.1)
  refine ⟨?_,?_,(last_gap (by decide) last_path).mp lo,(rank_lt_iff last_path Window.u_path).mpr (by decide +kernel)⟩
  · apply lt_of_lt_of_le _ (last_series.1.monotone (Nat.zero_le n))
    rw [high_eq,stage_eq]
    exact (rank_lt_iff high_path (repeated last_path 0)).mpr (by decide +kernel)
  rw [stage_eq,←repeat_series,←full_latch last_path]
  exact step_lt (sound030.ofPath last_path) ⟨by decide,n+2,rfl⟩

#print axioms last_series
#print axioms last_bounds
end R5Pos.EnumGraph
