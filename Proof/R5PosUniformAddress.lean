import R5PosUniformLimit
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000
noncomputable section
namespace R5Pos.UniformGraph
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO
open OrdinalBridge.TbmsLower.Beyond (Brick Valid mass_reach op_le)
open scoped Ordinal
open R5Pos.Uniform
open R5Pos.EnumGraph (pair slide_pair Match Controlled)
open R5Pos.Graph (total)
open R5TRExtraComplete (globalWO)
variable {V X Y : Diagram} {m : List Diagram} {a θ β : Ordinal.{0}} {b : Brick}
open OrdinalBridge OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open ForkGraph (digits run_digits)

def word := digits 3 ++ [3,1]
def address (n : ℕ) := word ++ [n+2]

theorem old (V : Diagram) : graph V 0 = ClosureGraph.top ClosureGraph.base V := graph_eq V 0

theorem literal : fromLimit 0 word = limit nested := by
  have e : fromLimit 0 word = run op (fromLimit 0 (digits 3)) [3,1] := by
    simp [word,fromLimit,run,List.foldl_append]
  rw [e,run_digits,limit_eq,old];cbv

theorem path : Path D (limit nested) := by rw [←literal];exact R5TriLower.via _

theorem digits_eq (n : ℕ) : fromLimit 0 (address n) = graph nested (n+1) := by
  rw [←series_eq,←full_latch path,←show limit nested = latch (EnumGraph.start nested) (rows nested) from rfl,←literal]
  simp [address,fromLimit,run,List.foldl_append]

theorem ranks (n : ℕ) : R (fromLimit 0 (address n)) = (Uniform.stage (n+1)).jump (R nested) ∧
    R (fromLimit 0 word) = Uniform.next (R nested) := by
  rw [digits_eq,literal];exact ⟨graph_rank (by decide) (reached path n),limit_rank (by decide) path⟩

theorem series_rank : StrictMono (fun n => R (fromLimit 0 (address n))) ∧
    (⨆ n, R (fromLimit 0 (address n))) = R (fromLimit 0 word) := by
  simp only [digits_eq,literal]
  exact ⟨fun _ _ h => rising path (Nat.succ_lt_succ h),(supremum path).symm⟩

theorem bounds (n : ℕ) : R (fromLimit 0 (digits 4)) < R (fromLimit 0 (address n)) ∧
    R (fromLimit 0 (address n)) < R (fromLimit 0 word) ∧ R (fromLimit 0 word) < total ∧
    R (fromLimit 0 word) < R OrdinalBridge.U := by
  have l := Graph.bounds
  have lo : R nested < total := l.1.trans (l.2.2.2.1.trans_lt l.2.2.2.2.2.1)
  rw [literal,digits_eq,ClosureGraph.literal,←old]
  refine ⟨rising path (Nat.zero_lt_succ n),?_,(gap (by decide) path).mp lo,(rank_lt_iff path Window.u_path).mpr (by decide +kernel)⟩
  rw [←series_eq,←full_latch path]
  exact step_lt (sound030.ofPath path) ⟨by decide,n+2,rfl⟩

#print axioms ranks
#print axioms bounds
end R5Pos.UniformGraph
