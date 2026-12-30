import R5PosDiagClosure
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
open OrdinalBridge.TbmsLower.Beyond (block_fixed block_strict bounded seat_step)

theorem small {u : Ordinal.{0}} (h : u < ω^ω) : u+1 < ω^ω :=
  (Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 Ordinal.omega0_ne_zero).succ_lt h

/-- 任意有效列表的质量恰在对角界时，最后一座的每一展开都回落到界内。 -/
theorem exact_block (ne : X ≠ []) (g : Valid P₀) (q : Path D Y) (ny : Y ≠ [])
    (l : mass (P₀++[Y]) = ω^ω) (p : Path D (X ++ TbmsLower.Beyond.block X (P₀++[Y]))) :
    R (X ++ TbmsLower.Beyond.block X (P₀++[Y])) = Diag.ceiling (R X) := by
  have v := List.length_pos_iff.mpr ne
  apply le_antisymm
  · rw [expand_lim (sound030.ofPath p) (seat_step v q ny p 0).1]
    apply Ordinal.iSup_le
    intro n
    have t := p.next (n+2) ((sound030.ofPath p).always _)
    obtain ⟨j,_,r⟩ := (seat_step v q ny p n).2
    rw [r] at t ⊢
    have u := small ((TR.mass_down P₀ q ny (n+2) j).trans_eq l)
    have good : Valid (P₀ ++ List.replicate j (op Y (n+2))) := by
      rw [Valid,List.forall_mem_append,List.forall_mem_replicate]
      exact ⟨g,.inr (q.next _ ((sound030.ofPath q).always _))⟩
    exact (bounded _ good v t (a:=R X) (phi_normal _).strictMono.le_apply).trans
      (((phi_normal _).monotone (Order.succ_le_iff.mpr (Diag.above _))).trans_eq (Diag.ceiling_fixed _ u))
  apply Ordinal.nfpFamily_le_fp (fun i => (phi_normal _).monotone) (Order.succ_le_iff.mpr (block_strict p))
  intro i
  apply (block_fixed v _ p ((show i.val < ω^ω from i.property).trans_eq l.symm)).le
  simp only [Valid,List.forall_mem_append,List.forall_mem_singleton];exact ⟨g,q⟩

def tile := IBLP.Shift.extra tileRoot 0

theorem tile_path : Path D tile := by
  have p : Path D (after tileRoot) := Window.u_path.trans (Path.ofPrefix (by decide))
  rw [show tile = op (after tileRoot) 1 by cbv];exact below_run p [1]

theorem tile_rank : R tile = ω := by
  let s : Link := ⟨tileRoot,0,Nat.zero_le _,(sound030.ofPath LimitGraph.root_path).rows⟩
  have h : R tile = R tileRoot * ω := s.times_omega rfl (by decide) (clean LimitGraph.root_path)
    (sound030.ofPath tile_path)
  rw [h,LimitGraph.root_rank,one_mul]

def diag (X : Diagram) := X ++ TbmsLower.Beyond.block X [tile]

theorem diag_eq (X : Diagram) : diag X = gate X ++ [⟨1,[X.length+3,X.length+4],[]⟩] := by
  simp [diag,TbmsLower.Beyond.block,gate_eq,seat,tile,IBLP.Shift.extra,tileRoot,TbmsLower.Ladder.block,
    closedTop,after,pushLine]

theorem price (p : Path D (diag X)) (ne : X ≠ []) : R (diag X) = Diag.ceiling (R X) :=
  exact_block (P₀:=[]) ne (by simp [Valid]) tile_path (by decide) (by simp [mass,tile_rank]) p

theorem gap (p : Path D (diag X)) (ne : X ≠ []) : R X < total ↔ R (diag X) < total := by
  rw [price p ne]
  exact ⟨Diag.strict globalWO,fun h => (Diag.above _).trans h⟩

theorem barrier (p : Path D X) (lo : R X.dropLast < total) (hi : total ≤ R X) (ne : A ≠ []) :
    X ≠ diag A := by
  rintro rfl
  have q := p
  rw [diag_eq] at q lo
  rw [List.dropLast_concat] at lo
  exact hi.not_gt ((gap p ne).mp ((ZetaGraph.gap (q.trans (Path.append _ _)) ne).mpr lo))

#print axioms price
#print axioms gap
end R5Pos.DiagGraph
