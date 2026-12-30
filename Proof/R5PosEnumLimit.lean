import R5PosEnumBrick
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

open R5Pos.Enum (stage familyD)
open R5Pos.Graph (total)
open R5TRExtraComplete (globalWO)

def start (V : Diagram) := V ++ [Line.mk 1 [0,1,V.length+1] []]
def rows (V : Diagram) := pair (V.length+1) (V.length+1)
def limit (V : Diagram) := latch (start V) (rows V)
def graph (V : Diagram) (n : ℕ) := V ++ (brick n).part V

theorem limit_eq (V : Diagram) : limit V = DiagGraph.fork V ++ [⟨1,[V.length+2,V.length+4],[]⟩] := by
  rw [VerticalGraph.fork_eq,←OrdinalBridge.TbmsLower.Beyond.triad_eq]
  simp [limit,latch,link,start,rows,pair,OrdinalBridge.TbmsLower.Beyond.triad,Nat.add_assoc]

theorem series_eq (V : Diagram) (n : ℕ) : series (start V) (rows V) (n+1) = graph V n := by
  induction n with
  | zero => rw [series_one];simp [start,rows,graph,brick,OrdinalBridge.TbmsLower.Beyond.triadBrick,
      OrdinalBridge.TbmsLower.Beyond.triad,pair]
  | succ n ih =>
    have l := congrArg List.length ih
    rw [series_len,graph,List.length_append,rows] at l
    have h : (start V).length = V.length+1 := by simp [start]
    rw [series,ih,tile,rows,slide_pair (by omega) (by omega),slide,if_pos (by omega),graph,graph,brick]
    change _ = V ++ ((brick n).part V ++ pair _ _)
    rw [List.append_assoc]
    congr 3; omega

theorem reached (p : Path D (limit V)) (n : ℕ) : Path D (graph V (n+1)) := by
  rw [←series_eq,←full_latch p]
  exact p.next _ ((sound030.ofPath p).always _)

theorem graph_rank (v : 0 < V.length) {n : ℕ} (p : Path D (graph V (n+1))) :
    R (graph V (n+1)) = price (stage n) (R V) := by
  rw [graph,brick,upgrade_eq] at p ⊢
  exact top_rank (match_stage n) v p

theorem supremum (p : Path D (limit V)) : R (limit V) = ⨆ n : ℕ, R (graph V (n+1)) := by
  rw [limit,limit_latch p]
  exact iSup_congr fun n => congrArg IBLP.Shift.R (series_eq V (n+1))

theorem rising (p : Path D (limit V)) : StrictMono (fun n : ℕ => R (graph V (n+1))) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have t := reached p (n+1)
  rw [graph,brick,upgrade_eq] at t
  rw [show graph V (n+1+1) = top (brick (n+1)) V from upgrade_eq _ _]
  apply proper_lt (sound030.ofPath t)
  · exact (List.prefix_append ..).trans (List.prefix_append ..)
  intro h
  have u := congrArg List.length h
  simp [graph,top,trunk,floor,block,row] at u

theorem limit_rank (v : 0 < V.length) (p : Path D (limit V)) :
    R (limit V) = nfpFamily familyD (Order.succ (R V)) := by
  refine le_antisymm ?_ ?_
  · rw [supremum p]
    apply Ordinal.iSup_le
    intro n
    rw [graph_rank v (reached p n)]
    exact nfp_le_fp (stage n).continuous.monotone (le_nfpFamily _ _)
      (nfpFamily_fp (f:=familyD) (i:=n) (stage n).continuous _).le
  apply nfpFamily_le_fp (fun i => (stage i).continuous.monotone)
  · rw [supremum p]
    exact (Order.succ_le_iff.mpr ((above _ _).trans_eq (graph_rank v (reached p 0)).symm)).trans (Ordinal.le_iSup _ 0)
  intro i
  rw [supremum p,familyD,(stage i).continuous.map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le
  intro n
  have u := (rising p).monotone (show n ≤ n+i by omega)
  have f : familyD (n+i) (R (graph V (n+i+1))) = R (graph V (n+i+1)) := by
    rw [graph_rank v (reached p (n+i))];exact nfp_fp (Enum.stage (n+i)).continuous _
  exact (((stage i).continuous.monotone u).trans_eq (Enum.inherit_fixed (by omega) f)).trans (Ordinal.le_iSup _ (n+i))

theorem gap (v : 0 < V.length) (p : Path D (limit V)) : R V < total ↔ R (limit V) < total := by
  rw [limit_rank v p]
  exact ⟨Enum.strict globalWO,fun h => (Order.succ_le_iff.mp (le_nfpFamily _ _)).trans h⟩

theorem unequal (v : 0 < V.length) (p : Path D (limit V)) : R (limit V) ≠ total := by
  intro e
  have l := (Order.succ_le_iff.mp (le_nfpFamily familyD (Order.succ (R V)))).trans_eq
    ((limit_rank v p).symm.trans e)
  exact ((gap v p).mp l).ne e

#print axioms limit_rank
#print axioms unequal
end R5Pos.EnumGraph
