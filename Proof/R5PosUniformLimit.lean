import R5PosUniformBrick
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
open EnumGraph (start)

def rows (V : Diagram) := triple (V.length+1) (V.length+1)
def limit (V : Diagram) := latch (start V) (rows V)

theorem limit_eq (V : Diagram) : limit V = graph V 0 ++ [⟨1,[V.length+2,V.length+5],[]⟩] := by
  simp [limit,latch,link,EnumGraph.start,rows,triple,EnumGraph.pair,graph,brick,up,ClosureGraph.base,Nat.add_assoc]

theorem series_eq (V : Diagram) (n : ℕ) : series (start V) (rows V) (n+1) = graph V n := by
  induction n with
  | zero => rw [series_one];simp [EnumGraph.start,rows,graph,brick,ClosureGraph.base,up]
  | succ n ih =>
    have l := congrArg List.length ih
    rw [series_len,graph,List.length_append,rows] at l
    have h : (start V).length = V.length+1 := by simp [EnumGraph.start]
    rw [series,ih,tile,rows,slide_triple (by omega) (by omega),slide,if_pos (by omega),graph,graph,brick]
    change _ = V ++ ((brick (n+1)).part V ++ triple _ _)
    rw [List.append_assoc]
    congr 3;omega

theorem reached (p : Path D (limit V)) (n : ℕ) : Path D (graph V (n+1)) := by
  rw [←series_eq,←full_latch p]
  exact p.next _ ((sound030.ofPath p).always _)

theorem supremum (p : Path D (limit V)) : R (limit V) = ⨆ n : ℕ, R (graph V (n+1)) := by
  rw [limit,limit_latch p]
  exact iSup_congr fun n => congrArg IBLP.Shift.R (series_eq V (n+1))

theorem chain_step {n : ℕ} (p : Path D (graph V (n+1))) : R (graph V n) < R (graph V (n+1)) := by
  simp only [graph,show brick (n+1+1) = up (brick (n+1)) from rfl,up] at p ⊢
  rw [←List.append_assoc] at p ⊢
  apply proper_lt (sound030.ofPath p) (List.prefix_append ..)
  simp [triple]

theorem rising (p : Path D (limit V)) : StrictMono (fun n : ℕ => R (graph V n)) :=
  strictMono_nat_of_lt_succ (fun n => chain_step (reached p n))
theorem limit_rank (v : 0 < V.length) (p : Path D (limit V)) :
    R (limit V) = Uniform.next (R V) := by
  refine le_antisymm ?_ ?_
  · rw [supremum p]
    apply Ordinal.iSup_le
    intro n
    rw [graph_rank v (reached p n)]
    exact nfp_le_fp (Uniform.stage (n+1)).first_normal.monotone (le_nfpFamily _ _)
      (nfpFamily_fp (f:=E) (i:=n+1) (Uniform.stage (n+1)).first_normal _).le
  apply nfpFamily_le_fp (fun i => (Uniform.stage i).first_normal.monotone)
  · rw [supremum p]
    exact (Order.succ_le_iff.mpr (((Uniform.stage 1).jump_gt _).trans_eq (graph_rank v (reached p 0)).symm)).trans
      (Ordinal.le_iSup _ 0)
  intro i
  rw [supremum p,(Uniform.stage i).first_normal.map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le
  intro n
  have u := (rising p).monotone (show n+1 ≤ n+i+1 by omega)
  have f : E (n+i+1) (R (graph V (n+i+1))) = R (graph V (n+i+1)) := by
    rw [graph_rank v (reached p (n+i))];exact nfp_fp (Uniform.stage (n+i+1)).first_normal _
  exact (((Uniform.stage i).first_normal.monotone u).trans_eq (Uniform.down (by omega) f)).trans (Ordinal.le_iSup _ (n+i))

theorem gap (v : 0 < V.length) (p : Path D (limit V)) : R V < total ↔ R (limit V) < total := by
  rw [limit_rank v p]
  exact ⟨Uniform.strict globalWO,fun h => (Order.succ_le_iff.mp (le_nfpFamily _ _)).trans h⟩

theorem unequal (v : 0 < V.length) (p : Path D (limit V)) : R (limit V) ≠ total := by
  intro e
  have l := (Order.succ_le_iff.mp (le_nfpFamily E (Order.succ (R V)))).trans_eq
    ((limit_rank v p).symm.trans e)
  exact ((gap v p).mp l).ne e

#print axioms limit_rank
#print axioms unequal
end R5Pos.UniformGraph
