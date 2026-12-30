import R5PosEnumLimit
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 10000000
noncomputable section
namespace R5Pos.EnumGraph
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO
open OrdinalBridge.TbmsLower.Beyond (seat Brick Bounded Starts Valid row seat_join seat_name
  slide_seat bound_next block_fp repeat_op mass_reach op_le)
open scoped Ordinal
open R5Pos.Enum (Base)
variable {V X Y : Diagram} {m : List Diagram} {a θ : Ordinal.{0}} {F : Base} {b : Brick}

open OrdinalBridge OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open R5Pos.Graph (total)
open ForkGraph (digits run_digits roof)

theorem literal : fromLimit 0 (digits 5) = limit nested := by rw [run_digits,limit_eq];cbv

theorem path : Path D (limit nested) := by rw [←literal];exact R5TriLower.via _

def address (n : ℕ) := digits 5 ++ [n+2]

theorem digits_eq (n : ℕ) : fromLimit 0 (address n) = graph nested (n+1) := by
  rw [←series_eq,←full_latch path,←show limit nested = latch (start nested) (rows nested) from rfl,←literal]
  simp [address,fromLimit,run,List.foldl_append]

theorem prices (n : ℕ) : R (fromLimit 0 (address n)) = price (Enum.stage n) (R nested) := by
  rw [digits_eq];exact graph_rank (by decide) (reached path n)

theorem series_rank : StrictMono (fun n => R (fromLimit 0 (address n))) ∧
    (⨆ n, R (fromLimit 0 (address n))) = R (fromLimit 0 (digits 5)) ∧
    R (fromLimit 0 (digits 5)) = nfpFamily Enum.familyD (Order.succ (R nested)) := by
  simp only [digits_eq,literal]
  exact ⟨rising path,(supremum path).symm,limit_rank (by decide) path⟩

theorem bounds (n : ℕ) : R (fromLimit 0 (digits 6)) < R (fromLimit 0 (address n)) ∧
    R (fromLimit 0 (address n)) < R (fromLimit 0 (digits 5)) ∧
    R (fromLimit 0 (digits 5)) < total ∧ R (fromLimit 0 (digits 5)) < R OrdinalBridge.U := by
  rw [literal]
  have l := Graph.bounds
  have lo : R nested < total := l.1.trans (l.2.2.2.1.trans_lt l.2.2.2.2.2.1)
  refine ⟨?_,?_,(gap (by decide) path).mp lo,(rank_lt_iff path Window.u_path).mpr (by decide +kernel)⟩
  · apply lt_of_lt_of_le _ (series_rank.1.monotone (Nat.zero_le n))
    rw [ForkGraph.literal_roof,digits_eq]
    exact (rank_lt_iff ForkGraph.roof_path (reached path 0)).mpr (by decide +kernel)
  rw [digits_eq,←series_eq,←full_latch path]
  exact step_lt (sound030.ofPath path) ⟨by decide,n+2,rfl⟩

#print axioms bounds
#print axioms series_rank
end R5Pos.EnumGraph
