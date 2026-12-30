import R5PosZetaStrict
/-! 原版 iBLP 的共同不动点扩展与有限层扩展的统一禁区。 -/
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 25000000
noncomputable section
namespace R5Pos.ZetaGraph
open IBLP IBLP.WF030 IBLP.Shift OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open R5Pos.Graph (total)
open R5TRExtraComplete (globalWO)
open R5Pos.Iter (eps zetaAbove zetaLimit)
open IBLP.Shift.TR (latch series)
open scoped Ordinal
variable {X A Y : Diagram}

open R5Pos.IterGraph (route crown ladder ladder_eq crown_eq)
open OrdinalBridge.TbmsLower.Ladder (block cell block_rank cell_rank)

def gate (X : Diagram) := latch (after X) (TbmsLower.Ladder.cell X)

theorem gate_eq (X : Diagram) : gate X = closedTop X ++ [⟨1,[X.length+2,X.length+3],[]⟩] := by
  simp [gate,TR.latch,TR.link,TbmsLower.Ladder.cell,closedTop,after]

theorem address : fromLimit 0 (route ++ [1]) = gate nested := by
  have h : fromLimit 0 route = closedTop nested ++ [⟨3,[0,1,20,21,22],[]⟩] := by cbv
  have r (s : List ℕ) : fromLimit 0 (route ++ s) = run op (fromLimit 0 route) s := by
    simp [fromLimit,run,List.foldl_append]
  rw [r,h,gate_eq];cbv

theorem rank (p : Path D (gate X)) (ne : X ≠ []) : R (gate X) = Zeta.threshold (R X) :=
  cell_rank (List.length_pos_iff.mpr ne) p

theorem gap (p : Path D (gate X)) (ne : X ≠ []) : R X < total ↔ R (gate X) < total := by
  rw [rank p ne]
  exact ⟨Zeta.strict globalWO, fun h => (Zeta.above _).trans h⟩

theorem all_blocks (p : Path D (gate X)) (ne : X ≠ []) (m : ℕ) :
    Path D (X ++ block X m) ∧ R (X ++ block X m) = Zeta.next (R X) m ∧
    R (X ++ block X m) < R (gate X) := by
  have l := List.length_pos_iff.mpr ne
  have t : Path D (X ++ block X m) ∧ R (X ++ block X m) < R (gate X) := by
    match m with
    | 0 =>
      have q := p
      rw [gate_eq] at q ⊢
      exact ⟨(q.trans (Path.append _ _)).trans (Path.append _ _),proper_lt (sound030.ofPath q)
        ((List.prefix_append ..).trans (List.prefix_append ..)) (by simp [TbmsLower.Ladder.block,closedTop,after])⟩
    | 1 =>
      have q := p
      rw [gate_eq] at q ⊢
      have e : X ++ block X 1 = closedTop X := by simp [TbmsLower.Ladder.block,closedTop,after]
      rw [e];exact ⟨q.trans (Path.append _ _),proper_lt (sound030.ofPath q) (List.prefix_append ..) (by simp)⟩
    | j+2 =>
      have h := sound030.ofPath p
      have t := p.next (j+2) (h.always _)
      have u := step_lt h (Y:=op (gate X) (j+2)) ⟨by simp [gate_eq],_,rfl⟩
      unfold gate at p t u ⊢
      rw [TR.full_latch p,TbmsLower.Ladder.cell_series l] at t u
      exact ⟨t,u⟩
  exact ⟨t.1,block_rank l t.1,t.2⟩

theorem block_gap {m : ℕ} (p : Path D (X ++ block X m)) (ne : X ≠ []) :
    R X < total ↔ R (X ++ block X m) < total := by
  rw [block_rank (List.length_pos_iff.mpr ne) p]
  exact ⟨fun h => (Zeta.next_le (Zeta.above _) (Zeta.threshold_fixed _ _)).trans_lt (Zeta.strict globalWO h),
    fun h => (Order.succ_le_iff.mp (Ordinal.le_nfp _ _)).trans h⟩

theorem barrier (p : Path D X) (lo : R X.dropLast < total) (hi : total ≤ R X) (ne : A ≠ []) :
    X ≠ gate A ∧ ∀ m, X ≠ A ++ block A m := by
  constructor
  · rintro rfl
    rw [gate_eq,List.dropLast_concat] at lo
    have q := p
    rw [gate_eq] at q
    exact hi.not_gt ((gap p ne).mp ((Star.down (q.trans (Path.append _ _))
      ((Path.append _ _).trans (Path.append _ _))).trans_lt lo))
  rintro m rfl
  apply hi.not_gt;apply (block_gap p ne).mp
  have s : A <+: (A ++ block A m).dropLast := by
    rw [List.dropLast_append_of_ne_nil (TbmsLower.Ladder.ne A m)];exact List.prefix_append ..
  exact (Star.down (p.next 0 ((sound030.ofPath p).always _)) (Path.ofPrefix s)).trans_lt lo

theorem low : R (ladder nested) < R (gate nested) ∧ R (gate nested) = Zeta.threshold (R nested) ∧
    R (gate nested) < total ∧ R (gate nested) < R U := by
  have p : Path D (gate nested) := by rw [←address];exact R5TriLower.via _
  have a := Graph.bounds
  have lo : R nested < total := a.1.trans (a.2.2.2.1.trans_lt a.2.2.2.2.2.1)
  refine ⟨?_,rank p (by decide),(gap p (by decide)).mp lo,
    (rank_lt_iff p Window.u_path).mpr (by decide +kernel)⟩
  rw [IterGraph.low.2.1,rank p (by decide)];exact Zeta.improve _

theorem terminal (p : Path D X) (e : R X = total) (ne : A ≠ []) :
    X ≠ gate A ∧ ∀ m, X ≠ A ++ block A m := by
  have nx : X ≠ [] := by
    intro h;rw [h,rank_empty] at e
    have q : Path D (gate nested) := by rw [←address];exact R5TriLower.via _
    exact ((rank_pos (sound030.ofPath q) (by decide)).trans low.2.2.1).ne e
  exact barrier p ((step_lt (sound030.ofPath p) ⟨nx,0,rfl⟩).trans_eq e) e.ge ne

theorem turn {n : ℕ} (p : Path D X) (hi : total ≤ R X) (t : R5TriDepth.turn X n)
    (pos : 0 < n) (ne : A ≠ []) : X ≠ gate A ∧ ∀ m, X ≠ A ++ block A m := by
  have h : R (op X 0) < total := (R5TriDepth.early_iff ((sound030.ofPath p).next _)).mp (t.2 0 pos)
  rw [IBLP.zero] at h
  exact barrier p h hi ne

#print axioms low
#print axioms terminal
#print axioms turn
end R5Pos.ZetaGraph
