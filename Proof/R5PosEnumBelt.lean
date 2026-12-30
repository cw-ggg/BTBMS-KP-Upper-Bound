import R5PosEnumOmega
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
open ForkGraph (digits run_digits)

def turn := digits 4 ++ [2] ++ List.replicate 20 0

def low := turn ++ [1,1,1]
def high := turn ++ [1,1,2,0]

theorem turn_eq : fromLimit 0 turn = limit nested ++ [Line.mk 1 [21,23,24] []] := by
  have e : fromLimit 0 (digits 4) = DiagGraph.fork nested ++ [⟨3,[0,1,20,21,23],[]⟩] := by rw [run_digits];cbv
  have t (s : List ℕ) : fromLimit 0 (digits 4 ++ s) = run op (fromLimit 0 (digits 4)) s := by
    simp [fromLimit,run,List.foldl_append]
  rw [turn,List.append_assoc,t,e,limit_eq];cbv

theorem more (s : List ℕ) : fromLimit 0 (turn ++ s) = run op (limit nested ++ [Line.mk 1 [21,23,24] []]) s := by
  rw [←turn_eq];simp [fromLimit,run,List.foldl_append]

theorem low_eq : fromLimit 0 low = cap nested omegaBrick := by rw [low,more,cap,omega_eq,limit_eq];cbv

theorem high_eq : fromLimit 0 high = top omegaBrick nested := by
  have e : floor omegaBrick nested = limit nested := omega_eq nested
  rw [high,more,top,trunk,e,limit_eq];cbv

theorem low_path : Path D (cap nested omegaBrick) := by rw [←low_eq];exact R5TriLower.via _
theorem high_path : Path D (top omegaBrick nested) := by rw [←high_eq];exact R5TriLower.via _

theorem cap_gap (v : 0 < V.length) (p : Path D (cap V omegaBrick)) :
    R V < total ↔ R (cap V omegaBrick) < total := by
  rw [cap_rank match_omega v p]
  exact ⟨Enum.joint_strict globalWO,fun h => (Order.succ_le_iff.mp (le_nfp _ _)).trans h⟩

theorem top_gap (v : 0 < V.length) (p : Path D (top omegaBrick V)) :
    R V < total ↔ R (top omegaBrick V) < total := by
  rw [top_rank match_omega v p]
  exact ⟨Enum.high_strict globalWO,fun h => (above _ _).trans h⟩

theorem more_prices : R (fromLimit 0 low) = nfp Enum.joint (Order.succ (R nested)) ∧
    R (fromLimit 0 high) = price omegaBase (R nested) := by
  rw [low_eq,high_eq]
  exact ⟨cap_rank match_omega (by decide) low_path,top_rank match_omega (by decide) high_path⟩

theorem more_bounds : R (fromLimit 0 (digits 5)) < R (fromLimit 0 low) ∧
    R (fromLimit 0 low) < R (fromLimit 0 high) ∧ R (fromLimit 0 high) < total ∧
    R (fromLimit 0 high) < R OrdinalBridge.U := by
  rw [literal,low_eq,high_eq]
  have lo : R nested < total := (gap (by decide) path).mpr (literal ▸ (bounds 0).2.2.1)
  exact ⟨(rank_lt_iff path low_path).mpr (by decide +kernel),
    (rank_lt_iff low_path high_path).mpr (by decide +kernel),(top_gap (by decide) high_path).mp lo,
    (rank_lt_iff high_path Window.u_path).mpr (by decide +kernel)⟩

#print axioms more_prices
#print axioms more_bounds
end R5Pos.EnumGraph
