import R5PosUniformTop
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
open ClosureGraph (top base)

def triple (h u : ℕ) : Diagram := pair h u ++ [⟨3,[0,1,h,u+1,u+3],[]⟩]

theorem slide_triple {c u : ℕ} (l : 1 < c) (j : c ≤ u+1) (h L i : ℕ) :
    (triple h u).map (pushLine (slide c L i)) = triple (slide c L i h) (u+i*L) := by
  have z : slide c L i 0 = 0 := if_pos (by omega)
  have o : slide c L i 1 = 1 := if_pos l
  have e : slide c L i (u+1) = u+i*L+1 := by rw [slide,if_neg (by omega)];omega
  have t : slide c L i (u+3) = u+i*L+3 := by rw [slide,if_neg (by omega)];omega
  rw [triple,List.map_append,slide_pair l j,triple]
  simp [pushLine,z,o,e,t]

def up (b : Brick) : Brick where
  part V := b.part V ++ triple (V.length+1) (V.length+(b.part V).length)
  nz V := by simp [triple]
  size V X := by simp [triple,EnumGraph.pair,b.size V X]
  shift := by
    intro V X v L i e
    rw [List.map_append,b.shift v L i e,slide_triple (by omega) (by omega)]
    rw [b.size V X,e,slide,if_neg (by omega)]
    congr 2 <;> omega

theorem up_eq (b : Brick) (V : Diagram) : V ++ (up b).part V = top b V := by
  simp [up,top,ClosureGraph.trunk,ClosureGraph.floor,ClosureGraph.block,triple,EnumGraph.pair,Nat.add_assoc]

variable {S : Scale}

theorem matching (ep : ∀ a, ω ^ S.derivative.fn a = S.derivative.fn a)
    (h : ∀ {V : Diagram}, 0 < V.length → Path D (V ++ b.part V) → R (V ++ b.part V) = S.jump (R V)) :
    Match b (S.next.H 0) := by
  rw [S.next_zero]
  refine ⟨ep,?_,?_⟩
  · intro V a v p l
    change _ ≤ deriv S.firstVal (a+1)
    rw [h v p,deriv_add_one]
    exact nfp_monotone S.first_normal.monotone (Order.succ_le_succ l)
  intro V v p
  rw [h v p]
  have m : S.jump (R V) ∈ Set.range (deriv S.firstVal) := by
    rw [mem_range_deriv S.first_normal];exact nfp_fp S.first_normal _
  obtain ⟨i,e⟩ := m
  exact ⟨i,(S.jump_gt _).trans_eq e.symm,e.le⟩

theorem promote (ok : Match b (S.H 0)) : Match (up b) (S.next.H 0) := by
  apply matching
  · intro a
    have f := deriv_fp S.first_normal a
    exact S.eps ok f ((S.H _).pos.trans_eq f)
  intro V v p
  rw [up_eq] at p ⊢
  simpa only [max_eq_right (show 0 ≤ R V from bot_le)] using S.top_rank ok v p

noncomputable def brick : ℕ → Brick
  | 0 => base
  | n+1 => up (brick n)

theorem match_stage (n : ℕ) : Match (brick (n+1)) ((Uniform.stage (n+1)).H 0) := by
  induction n with
  | zero =>
    refine matching (S:=Scale.initial) ?_ ?_
    · intro a
      exact ClosureGraph.eps (deriv_fp Scale.initial.first_normal _)
    intro V v p
    rw [brick,up_eq] at p ⊢
    exact ClosureGraph.top_rank v p
  | succ n ih => rw [Uniform.stage,brick];exact promote ih

def graph (V : Diagram) (n : ℕ) := V ++ (brick (n+1)).part V

theorem graph_eq (V : Diagram) (n : ℕ) : graph V n = top (brick n) V := up_eq _ _

theorem graph_rank (v : 0 < V.length) {n : ℕ} (p : Path D (graph V n)) :
    R (graph V n) = (Uniform.stage n).jump (R V) := by
  rw [graph_eq] at p ⊢
  cases n with
  | zero => exact ClosureGraph.top_rank v p
  | succ n => simpa only [max_eq_right (show 0 ≤ R V from bot_le)] using (Uniform.stage (n+1)).top_rank (match_stage n) v p

#print axioms graph_rank
end R5Pos.UniformGraph
