import R5PosDiagGraph
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 25000000
noncomputable section
namespace R5Pos.DiagGraph
open IBLP IBLP.WF030 IBLP.Shift OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open R5Pos.Graph (total)
open R5TRExtraComplete (globalWO)
open IBLP.Shift.TR (latch series mass)
open scoped Ordinal
open OrdinalBridge.TbmsLower (phi phi_normal)
open OrdinalBridge.TbmsLower.Beyond (Valid seat)
open R5Pos.ZetaGraph (gate gate_eq)
variable {X A Y : Diagram} {P₀ : List Diagram}
open R5Pos.IterGraph (route path1 front Frame U_frame P_frame path_front)

def fork (A : Diagram) := closedTop A ++ [⟨3,[0,1,A.length+1,A.length+2,A.length+3],[]⟩]

def high (A : Diagram) := gate A ++ [⟨1,[A.length+2,A.length+3,A.length+4],[]⟩]

def digits := route ++ [2] ++ List.replicate 19 0 ++ [1]

theorem literal : fromLimit 0 route = fork nested := by cbv

theorem address : fromLimit 0 digits = diag nested := by
  have r (s : List ℕ) : fromLimit 0 (route ++ s) = run op (fromLimit 0 route) s := by
    simp [fromLimit,run,List.foldl_append]
  rw [digits,List.append_assoc,List.append_assoc,r,literal,diag_eq,gate_eq];cbv

theorem low : R (LimitGraph.square nested) < R (diag nested) ∧ R (diag nested) = Diag.ceiling (R nested) ∧
    R (diag nested) < total ∧ R (diag nested) < R U := by
  have p : Path D (diag nested) := by rw [←address];exact R5TriLower.via _
  have a := Graph.bounds
  have lo : R nested < total := a.1.trans (a.2.2.2.1.trans_lt a.2.2.2.2.2.1)
  refine ⟨?_,price p (by decide),(gap p (by decide)).mp lo,
    (rank_lt_iff p Window.u_path).mpr (by decide +kernel)⟩
  rw [LimitGraph.low.2.1,price p (by decide)];exact (Diag.stronger globalWO lo).1

def Frame3 (A : Diagram) := A = U ∨ A = P ∨ A = nested

theorem frame (a : Frame3 A) : high A <+: op (fork A) 2 ∧ path1 (high A) 1 = diag A ∧
    (Line.mk 1 [A.length+2,A.length+3] []).key <
    (Line.mk 3 [0,1,A.length+1,A.length+2,A.length+3] []).key := by
  refine ⟨List.prefix_iff_eq_take.mpr ?_,?_,?_⟩
  · rcases a with rfl|rfl|rfl <;> cbv
  · rw [diag_eq];rcases a with rfl|rfl|rfl <;> cbv
  rcases a with rfl|rfl|rfl <;> decide

theorem before (a : Frame3 A) (q : Path D X) (p : Path D (fork A)) (h : gate A <+: X) : R X < R (fork A) := by
  apply (rank_lt_iff q p).mpr
  obtain ⟨Z,rfl⟩ := h
  rw [gate_eq,fork,keys,keys,List.append_assoc,List.map_append,List.map_append,List.map_append]
  generalize (closedTop A).map Line.key = s
  induction s with
  | nil => exact List.cons_lt_cons_iff.mpr (.inl (frame a).2.2)
  | cons t l ih => exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl,ih⟩)

def branch (X A : Diagram) := high A <+: X ∨ (diag A <+: X ∧ A.length+4 < X.length)

theorem between (a : Frame3 A) (p : Path D (fork A)) (q : Path D X) (e : R X = total)
    (lo : R A < total) (hi : R X < R (fork A)) : branch X A := by
  have y := (p.next 2 ((sound030.ofPath p).always _)).trans (Path.ofPrefix (frame a).1)
  have z : Path D (path1 (high A) 1) := below_run y _
  have u := z
  rw [(frame a).2.1] at u
  have g := ((gap u (by rcases a with rfl|rfl|rfl <;> decide)).mp lo).trans_eq e.symm
  rw [←(frame a).2.1] at g
  obtain ⟨i,l,h,_⟩ := IterGraph.descend p q (frame a).1 g.le hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact .inl h
  have len : (path1 (high A) 1).length = A.length+4 := by
    rw [(frame a).2.1,diag_eq,gate_eq];simp [closedTop,after]
  refine .inr ⟨by rw [←(frame a).2.1];exact h,?_⟩
  exact lt_of_not_ge fun h0 => g.ne (congrArg R (h.eq_of_length_le (h0.trans_eq len.symm)))

#print axioms low
#print axioms between
end R5Pos.DiagGraph
