import R5PosDiagTransfer
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 25000000
noncomputable section
namespace R5Pos.VerticalGraph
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
open R5Pos.DiagGraph (fork)
open OrdinalBridge.TbmsLower.Beyond (gamma gamma_base top_rank top_op joint joint_eq)

theorem fork_eq (A : Diagram) : fork A = TbmsLower.Beyond.top A := by
  rw [TbmsLower.Beyond.top,TbmsLower.Beyond.trunk_len,TbmsLower.Beyond.trunk_eq]
  simp [fork,TbmsLower.Beyond.floor,TbmsLower.Beyond.block,TbmsLower.Ladder.block,closedTop,after,quad]

theorem price (p : Path D (fork A)) (ne : A ≠ []) : R (fork A) = gamma (R A) := by
  rw [fork_eq] at p ⊢
  exact top_rank (List.length_pos_iff.mpr ne) p

theorem gap (p : Path D (fork A)) (ne : A ≠ []) : R A < total ↔ R (fork A) ≤ total := by
  rw [price p ne]
  exact ⟨Vertical.gamma_le globalWO,fun h => (gamma_base _).trans_le h⟩

theorem no_inside (p : Path D (fork A)) (ne : A ≠ []) (lo : R A < total)
    (q : Path D X) (e : R X = total) (hi : R X ≤ R (fork A)) : X = fork A :=
  TR.same_rank q p (le_antisymm hi (((gap p ne).mp lo).trans_eq e.symm))

theorem child (p : Path D (fork A)) (ne : A ≠ []) (n : ℕ) :
    R A < total ↔ R (op (fork A) (n+2)) < total := by
  rw [fork_eq] at p ⊢
  have g : Path D (TbmsLower.Beyond.trunk A) := p.trans (Path.append _ _)
  have r := (sound030.ofPath g).rows
  let s := joint A r
  have v := p.next (n+2) ((sound030.ofPath p).always _)
  have e : op (TbmsLower.Beyond.top A) (n+2) = A ++ TbmsLower.Beyond.block A [s.rep (n+1)] :=
    (top_op p r n).trans ((s.rep_next (n+1)).trans (joint_eq r _))
  refine ⟨fun l => (step_lt (sound030.ofPath p) ⟨by simp [TbmsLower.Beyond.top],_,rfl⟩).trans_le
    ((top_rank (List.length_pos_iff.mpr ne) p).trans_le (Vertical.gamma_le globalWO l)),?_⟩
  rw [e] at v ⊢
  exact fun h => (TbmsLower.Beyond.block_strict v).trans h

theorem supremum (p : Path D (fork A)) : R (fork A) = ⨆ n : ℕ, R (op (fork A) (n+2)) := by
  rw [fork_eq] at p ⊢
  exact expand_lim (sound030.ofPath p) (by rw [TbmsLower.Beyond.top_cut];decide)

#print axioms gap
#print axioms child
end R5Pos.VerticalGraph
