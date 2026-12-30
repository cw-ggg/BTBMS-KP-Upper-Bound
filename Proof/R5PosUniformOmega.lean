import R5PosUniformLater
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

def omegaBrick : Brick where
  part V := (brick 1).part V ++ [Line.mk 1 [V.length+2,V.length+5] []]
  nz V := by simp
  size V X := by simp [(brick 1).size V X]
  shift := by
    intro V X v L i e
    rw [List.map_append,(brick 1).shift v L i e]
    simp [pushLine,slide,e,show ¬V.length+2 < V.length+1 by omega,show ¬V.length+5 < V.length+1 by omega]
    all_goals omega

theorem omega_eq (V : Diagram) : V ++ omegaBrick.part V = limit V := by
  rw [limit_eq,graph,List.append_assoc];rfl

theorem match_omega : Match omegaBrick jointBase := by
  constructor
  · intro a
    exact Uniform.eps (x:=jointBase.fn a) (fun i => derivFamily_fp (f:=E) (i:=i) (Uniform.stage i).first_normal a)
  · intro V a v p h
    rw [omega_eq] at p ⊢
    change _ ≤ derivFamily E (a+1)
    rw [limit_rank v p,derivFamily_add_one]
    exact nfpFamily_le_fp (fun i => (Uniform.stage i).first_normal.monotone)
      ((Order.succ_le_succ h).trans (le_nfpFamily _ _))
      (fun i => (nfpFamily_fp (f:=E) (i:=i) (Uniform.stage i).first_normal _).le)
  intro V v p
  rw [omega_eq] at p ⊢
  rw [limit_rank v p]
  have g : Uniform.next (R V) ∈ Set.range (derivFamily E) := by
    rw [mem_range_derivFamily (fun i => (Uniform.stage i).first_normal)]
    exact joint_next _
  obtain ⟨i,e⟩ := g
  exact ⟨i,(next_gt _).trans_eq e.symm,e.le⟩

noncomputable def layers (b : Brick) : ℕ → Brick
  | 0 => b
  | n+1 => up (layers b n)

def tileTriple (b : Brick) (V : Diagram) := triple (V.length+1) (V.length+(b.part V).length)
def repeatTriple (b : Brick) (V : Diagram) := latch (V ++ b.part V) (tileTriple b V)
def repeatGraph (b : Brick) (V : Diagram) (n : ℕ) := V ++ (layers b n).part V

theorem repeat_series (b : Brick) (V : Diagram) (n : ℕ) :
    series (V ++ b.part V) (tileTriple b V) n = repeatGraph b V n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have l := congrArg List.length ih
    rw [series_len,repeatGraph,List.length_append,tileTriple,List.length_append] at l
    have k := List.length_pos_iff.mpr (b.nz V)
    rw [series,ih,tile,tileTriple,List.length_append,slide_triple (by omega) (by omega),slide,if_pos (by omega),
      repeatGraph,repeatGraph,layers]
    change _ = V ++ ((layers b n).part V ++ triple _ _)
    rw [List.append_assoc]
    congr 3

variable {f : ℕ → Scale}

theorem layer_match (ok : Match b ((f 0).H 0)) (st : ∀ j, f (j+1) = (f j).next) (n : ℕ) :
    Match (layers b n) ((f n).H 0) := by
  induction n with
  | zero => exact ok
  | succ n ih => rw [layers,st];exact promote ih

theorem repeated (p : Path D (repeatTriple b V)) (n : ℕ) : Path D (repeatGraph b V (n+2)) := by
  rw [←repeat_series,←full_latch p]
  exact p.next _ ((sound030.ofPath p).always _)

theorem repeated_rank (ok : Match b ((f 0).H 0)) (st : ∀ j, f (j+1) = (f j).next)
    (v : 0 < V.length) {n : ℕ} (p : Path D (repeatGraph b V (n+1))) :
    R (repeatGraph b V (n+1)) = (f n).jump (R V) := by
  rw [repeatGraph,layers,up_eq] at p ⊢
  simpa only [max_eq_right (show 0 ≤ R V from bot_le)] using (f n).top_rank (layer_match ok st n) v p

theorem repeated_sup (p : Path D (repeatTriple b V)) : R (repeatTriple b V) = ⨆ n : ℕ, R (repeatGraph b V (n+2)) := by
  rw [repeatTriple,limit_latch p]
  exact iSup_congr fun n => congrArg IBLP.Shift.R (repeat_series b V (n+2))

theorem repeated_rising (p : Path D (repeatTriple b V)) : StrictMono (fun n : ℕ => R (repeatGraph b V (n+2))) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have t := repeated p (n+1)
  rw [repeatGraph,layers,up_eq] at t
  rw [show repeatGraph b V (n+2+1) = ClosureGraph.top (layers b (n+2)) V from up_eq _ _]
  apply proper_lt (sound030.ofPath t)
  · exact (List.prefix_append ..).trans (List.prefix_append ..)
  intro h
  have u := congrArg List.length h
  simp [repeatGraph,ClosureGraph.top,ClosureGraph.trunk,ClosureGraph.floor,ClosureGraph.block,EnumGraph.pair] at u

theorem repeat_rank (ok : Match b ((f 0).H 0)) (st : ∀ j, f (j+1) = (f j).next) (v : 0 < V.length) (p : Path D (repeatTriple b V)) :
    R (repeatTriple b V) = nfpFamily (fun j => (f j).firstVal) (Order.succ (R V)) := by
  refine le_antisymm ?_ ?_
  · rw [repeated_sup p]
    apply Ordinal.iSup_le
    intro n
    rw [repeated_rank ok st v (repeated p n)]
    exact nfp_le_fp (f (n+1)).first_normal.monotone (le_nfpFamily _ _)
      (nfpFamily_fp (f:=(fun j => (f j).firstVal)) (i:=n+1) (f (n+1)).first_normal _).le
  apply nfpFamily_le_fp (fun i => (f i).first_normal.monotone)
  · rw [repeated_sup p]
    exact (Order.succ_le_iff.mpr (((f 1).jump_gt _).trans_eq (repeated_rank ok st v (repeated p 0)).symm)).trans (Ordinal.le_iSup _ 0)
  intro i
  rw [repeated_sup p,(f i).first_normal.map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le
  intro n
  have u := (repeated_rising p).monotone (show n ≤ n+i by omega)
  have fp : (f (n+i+1)).firstVal (R (repeatGraph b V (n+i+2))) = R (repeatGraph b V (n+i+2)) := by
    rw [repeated_rank ok st v (repeated p (n+i))];exact nfp_fp (f (n+i+1)).first_normal _
  exact (((f i).first_normal.monotone u).trans_eq (Uniform.down_seq f st (by omega) fp)).trans (Ordinal.le_iSup _ (n+i))

#print axioms repeat_rank
end R5Pos.UniformGraph
