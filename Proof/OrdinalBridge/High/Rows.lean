import OrdinalBridge.High.Nested

/-! The period-three rows with common fourth point, and their literal limit. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open scoped Ordinal
open Beyond (Brick Valid Bounded Starts floor trunk)
noncomputable section
variable {V : Diagram} {B : Brick} {F : Seed} {P : Piece} {G : Rule}

def extend (P : Piece) : Piece where
  rows h u := P.rows h u ++ [⟨3,[0,1,h,u+1,u+P.width+1],[]⟩]
  width := P.width+1
  pos := Nat.zero_lt_succ _
  size := by simp [P.size]
  move := by
    intro c u l j h L i
    rw [List.map_append,P.move l j]
    simp [pushLine,slide,l,show 0 < c by omega,show ¬u+1 < c by omega,show ¬u+P.width+1 < c by omega]
    all_goals omega

theorem Controls.extend (c : Controls P G) : Controls (extend P) (nextRule G) := by
  intro B F r V v p
  have e : V ++ B.part V ++ (Higher.extend P).rows (V.length+1) (V ++ B.part V).length = crown P B V := by
    simp [Higher.extend,crown,stem,root,P.size,Nat.add_assoc]
  rw [e] at p ⊢
  exact c.crown_rank r v p

def patternRows (n : ℕ) := extend^[n] single

theorem all_controls (n : ℕ) : Controls (patternRows n) (rule n) := by
  induction n with
  | zero => exact single_control
  | succ n ih =>
    rw [patternRows,rule,Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ih.extend

def line (V : Diagram) : Diagram :=
  [⟨3,[0,1,V.length+1,(floor V).length+1,(trunk V).length+1],[]⟩]

def runs (V : Diagram) (n : ℕ) := series (trunk V) (line V) n

theorem runs_eq (v : 0 < V.length) (n : ℕ) :
    runs V n = floor V ++ (patternRows n).rows (V.length+1) (floor V).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [patternRows,Function.iterate_succ_apply']
    change runs V (n+1) = floor V ++ (extend (patternRows n)).rows (V.length+1) (floor V).length
    have len := congrArg List.length ih
    rw [List.length_append,Piece.size] at len
    rw [extend,←List.append_assoc,←ih,←len]
    rw [runs,series]
    congr 1
    have fl := floor_len V
    have tl := Beyond.trunk_len V
    simp [tile,runs,series_len,line,pushLine,slide,show 1 < (trunk V).length+1 by omega,
      show V.length+1 < (trunk V).length+1 by omega,show (floor V).length+1 < (trunk V).length+1 by omega]
    all_goals omega

theorem runs_rank (v : 0 < V.length) (n : ℕ) (p : Path IBLP.D (runs V (n+1))) :
    R (runs V (n+1)) = heights (R V) n := by
  rw [runs_eq v] at p ⊢
  have t := all_controls (n+1) base_regular v p
  rw [rule,Function.iterate_succ_apply'] at t
  exact t

def ceiling (V : Diagram) := latch (trunk V) (line V)

theorem ceiling_rank (v : 0 < V.length) (p : Path IBLP.D (ceiling V)) :
    R (ceiling V) = ⨆ n : ℕ, heights (R V) (n+1) := by
  rw [ceiling] at p ⊢
  rw [limit_latch p]
  apply iSup_congr
  intro n
  have t := p.next (n+2) ((sound030.ofPath p).always _)
  rw [full_latch p] at t
  exact runs_rank v (n+1) t

def upperLoop := fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1,1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem upper_address : upperLoop = ceiling four := by
  change run op (fromLimit 0 [2]) (List.replicate 7 1 ++ [2,2] ++ List.replicate 3 1) = _
  rw [from02];cbv

theorem upper_path : Path IBLP.D upperLoop := by
  change Path IBLP.D (run op (fromLimit 0 [2]) (List.replicate 7 1 ++ [2,2] ++ List.replicate 3 1))
  rw [from02];exact below_run Path.belowB _

theorem upper_rank : R upperLoop = ⨆ n : ℕ, heights (R (fromLimit 0 [1])) (n+1) := by
  have p := upper_path
  rw [upper_address] at p ⊢
  rw [from01];exact ceiling_rank (by decide) p

theorem upper_lt : R upperLoop < type Before := by
  rw [upper_rank,from01]
  refine lt_of_le_of_lt (Ordinal.iSup_le_iff.mpr ?_) (heights_lt (YNext.one.trans_lt strict_bounds.1))
  exact fun n => Ordinal.le_iSup (heights (R four)) (n+1)

set_option maxRecDepth 16384 in
theorem controller_below : R controller < R upperLoop := by
  exact step_lt (sound030.ofPath upper_path) ⟨by rw [upper_address];decide,1,rfl⟩

theorem new_window : R old < R limitPair ∧ R limitPair < R (op controller 2) ∧
    R (op controller 2) < R controller ∧ R controller < R upperLoop ∧ R upperLoop < type Before ∧
    type Before < R (fromLimit 0 [2,2]) := by
  exact ⟨strict_bounds_pair.1,limit_child,
    step_lt (sound030.ofPath controller_path) ⟨by rw [controller_address];decide,2,rfl⟩,
    controller_below,upper_lt,Upstream.tbms_window.2⟩

#print axioms all_controls
#print axioms upper_rank
#print axioms new_window
end
end OrdinalBridge.TbmsLower.Higher
