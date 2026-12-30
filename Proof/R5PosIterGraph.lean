import R5PosIterRepeat
import R5PosDeepGraph
import OrdinalBridge.TbmsClosed
/-! 原版的 ζ 后继和迭代极限，及其统一禁区。 -/
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 25000000
noncomputable section
namespace R5Pos.IterGraph
open IBLP IBLP.WF030 IBLP.Shift OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open R5Pos.Graph (total)
open R5TRExtraComplete (globalWO)
open R5Pos.Iter (eps zetaAbove zetaLimit)
open IBLP.Shift.TR (latch series)
open scoped Ordinal
variable {X A Y : Diagram}

def crown (X : Diagram) := latch X (TbmsLower.Ladder.block X 1)

theorem crown_eq (X : Diagram) : crown X = closedTop X ++ [⟨1,[X.length+1,X.length+3],[]⟩] := by
  simp [crown,TR.latch,TbmsLower.Ladder.block,TR.link,closedTop,after]

theorem seq (p : Path D (crown X)) (m : ℕ) : Path D (series X (TbmsLower.Ladder.block X 1) m) := by
  match m with
  | 0 => exact (p.trans (Path.append _ _)).trans (Path.append _ _)
  | 1 => rw [TR.series_one];exact p.trans (Path.append _ _)
  | j+2 => rw [←TR.full_latch p];exact p.next _ ((sound030.ofPath p).always _)

theorem seq_rank (p : Path D (crown X)) (l : 0 < X.length) (m : ℕ) :
    R (series X (TbmsLower.Ladder.block X 1) m) = zetaAbove^[m] (R X) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let V := series X (TbmsLower.Ladder.block X 1) m
    have b : series X (TbmsLower.Ladder.block X 1) (m+1) = closedTop V := by
      rw [TR.series,TR.tile,TbmsLower.Ladder.move (X:=V) l _ _ (TR.series_len ..)]
      change V ++ _ = _
      simp [TbmsLower.Ladder.block,closedTop,after]
    have z := seq p (m+1)
    rw [b] at z ⊢
    rw [Function.iterate_succ_apply',←ih,TbmsLower.closed_rank
      (List.ne_nil_of_length_pos (by unfold V;rw [TR.series_len];omega)) z];rfl

theorem rising (a : Ordinal.{0}) : StrictMono (fun j : ℕ => zetaAbove^[j] a) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [Function.iterate_succ_apply']
  exact Order.succ_le_iff.mp (Ordinal.le_nfp _ _)

theorem price (p : Path D (crown X)) (ne : X ≠ []) : R (crown X) = zetaLimit (R X) := by
  rw [crown,TR.limit_latch p]
  apply le_antisymm <;> apply Ordinal.iSup_le
  · intro j;rw [seq_rank p (List.length_pos_iff.mpr ne)]
    exact Ordinal.le_iSup _ (j+2)
  intro j
  apply le_trans _ (Ordinal.le_iSup _ j)
  rw [seq_rank p (List.length_pos_iff.mpr ne)]
  exact (rising _ (show j < j+2 by omega)).le

theorem gap (p : Path D (crown X)) (ne : X ≠ []) :
    R X < total ↔ R (crown X) < total := by
  rw [price p ne]
  exact ⟨Iter.zeta_limit globalWO,fun h => (Ordinal.le_iSup (fun j : ℕ => zetaAbove^[j] (R X)) 0).trans_lt h⟩

theorem inside (p : Path D (crown X)) (ne : X ≠ []) (pre : four <+: X) :
    R (peak X) < R (closedTop X) ∧ R (closedTop X) < R (crown X) := by
  have q : Path D (closedTop X) := by rw [crown_eq] at p;exact p.trans (Path.append _ _)
  have h := sound030.ofPath q
  have b : R (closedTop X) = zetaAbove (R X) := TbmsLower.closed_rank ne q
  refine ⟨?_,?_⟩
  · rw [←closed_hop pre h];exact step_lt h ⟨by simp [closedTop],1,rfl⟩
  rw [b,price p ne]
  exact (rising (R X) (show 1 < 2 by decide)).trans_le (Ordinal.le_iSup _ 2)

def route := DeepGraph.start ++ [2] ++ List.replicate 10 0

theorem addresses : fromLimit 0 (route ++ [0]) = closedTop nested ∧
    fromLimit 0 (route ++ [1,1,1]) = crown nested := by
  have h : fromLimit 0 route = closedTop nested ++ [⟨3,[0,1,20,21,22],[]⟩] := by cbv
  have r (s : List ℕ) : fromLimit 0 (route ++ s) = run op (fromLimit 0 route) s := by
    simp [fromLimit,run,List.foldl_append]
  rw [r,r,h,crown_eq];constructor <;> cbv

theorem reached : Path D (crown nested) := by rw [←addresses.2];exact R5TriLower.via _

theorem bounds : R (peak nested) < R (closedTop nested) ∧
    R (closedTop nested) = zetaAbove (R nested) ∧ R (closedTop nested) < R (crown nested) ∧
    R (crown nested) = zetaLimit (R nested) ∧ R (crown nested) < total ∧ R (crown nested) < R U := by
  have h := inside reached (by decide) (List.prefix_iff_eq_take.mpr (by cbv))
  have p := reached
  rw [crown_eq] at p
  have a := Graph.bounds
  have lo : R nested < total := a.1.trans (a.2.2.2.1.trans_lt a.2.2.2.2.2.1)
  exact ⟨h.1,TbmsLower.closed_rank (by decide) (p.trans (Path.append _ _)),h.2,
    price reached (by decide),(gap reached (by decide)).mp lo,
    (rank_lt_iff reached Window.u_path).mpr (by decide +kernel)⟩

theorem barrier (p : Path D X) (lo : R X.dropLast < total) (hi : total ≤ R X)
    (a : A ≠ []) : X ≠ closedTop A ∧ X ≠ crown A := by
  constructor
  · rintro rfl
    rw [closedTop,List.dropLast_concat] at lo
    have q := p.trans (Path.append (after A) _)
    rw [TbmsLower.closed_rank a p] at hi
    exact hi.not_gt (Iter.zeta globalWO ((Star.down q (Path.append _ _)).trans_lt lo))
  rintro rfl
  rw [crown_eq,List.dropLast_concat] at lo
  have t := p
  rw [crown_eq] at t
  have q := (t.trans (Path.append _ _)).trans (Path.append _ _)
  exact hi.not_gt ((gap p a).mp ((Star.down q (Path.append _ _)).trans_lt
    ((Star.down (t.trans (Path.append _ _)) (Path.append _ _)).trans_lt lo)))
theorem terminal (p : Path D X) (e : R X = total) (a : A ≠ []) : X ≠ closedTop A ∧ X ≠ crown A := by
  have ne : X ≠ [] := by
    intro h;rw [h,rank_empty] at e
    exact ((rank_pos (sound030.ofPath reached) (by decide)).trans bounds.2.2.2.2.1).ne e
  exact barrier p ((step_lt (sound030.ofPath p) ⟨ne,0,rfl⟩).trans_eq e) e.ge a

theorem turn {n : ℕ} (p : Path D X) (hi : total ≤ R X) (t : R5TriDepth.turn X n)
    (pos : 0 < n) (a : A ≠ []) : X ≠ closedTop A ∧ X ≠ crown A := by
  have h : R (op X 0) < total := (R5TriDepth.early_iff ((sound030.ofPath p).next _)).mp (t.2 0 pos)
  rw [IBLP.zero] at h
  exact barrier p h hi a

#print axioms bounds
#print axioms turn
end R5Pos.IterGraph
