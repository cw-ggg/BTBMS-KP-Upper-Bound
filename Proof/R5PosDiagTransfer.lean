import R5PosDiagInputs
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
open OrdinalBridge.TbmsLower.Beyond (endSeat asBrick decor)

theorem seat_cross (ne : X ≠ []) (g : Valid P₀) (q : Path D Y)
    (p : Path D (X ++ TbmsLower.Beyond.block X (P₀++[Y])))
    (h : Cross (X ++ TbmsLower.Beyond.block X (P₀++[Y]))) : Y ≠ [] ∧ Cross Y := by
  have v : Valid (P₀++[Y]) := by simp only [Valid,List.forall_mem_append,List.forall_mem_singleton];exact ⟨g,q⟩
  have l := h.1
  have b := p.next 0 ((sound030.ofPath p).always _)
  rw [IBLP.zero] at b
  by_cases ny : Y = []
  · subst Y
    have e : (X ++ TbmsLower.Beyond.block X (P₀++[[]])).dropLast = X ++ TbmsLower.Beyond.block X P₀ := by
      rw [endSeat,seat,List.map_nil,List.append_nil,List.dropLast_concat]
    rw [e] at b l
    obtain ⟨a,c⟩ := (block_gap ne g b).mp l
    apply False.elim;apply h.2.not_gt
    apply (block_gap ne v p).mpr
    simp only [List.forall_mem_append,List.forall_mem_singleton,rank_empty]
    exact ⟨a,c,Vertical.pos globalWO⟩
  have e : (X ++ TbmsLower.Beyond.block X (P₀++[Y])).dropLast = X ++ TbmsLower.Beyond.block X (P₀++[Y.dropLast]) := by
    rw [endSeat,endSeat,seat,seat,←List.append_assoc,List.dropLast_append_of_ne_nil (by simp [ny]),
      ←List.map_dropLast,List.append_assoc]
  rw [e] at b l
  have f := q.next 0 ((sound030.ofPath q).always _)
  rw [IBLP.zero] at f
  have g0 : Valid (P₀++[Y.dropLast]) := by
    simp only [Valid,List.forall_mem_append,List.forall_mem_singleton];exact ⟨g,f⟩
  obtain ⟨a,c⟩ := (block_gap ne g0 b).mp l
  simp only [List.forall_mem_append,List.forall_mem_singleton] at c
  refine ⟨ny,c.2,le_of_not_gt fun t => h.2.not_gt ((block_gap ne v p).mpr ⟨a,?_⟩)⟩
  simp only [List.forall_mem_append,List.forall_mem_singleton];exact ⟨c.1,t⟩

theorem no_floor_cross (ne : X ≠ []) (p : Path D (X ++ TbmsLower.Beyond.block X [])) :
    ¬Cross (X ++ TbmsLower.Beyond.block X []) := by
  rintro ⟨l,h⟩
  change R (X ++ [_]).dropLast < _ at l
  rw [List.dropLast_concat] at l
  exact h.not_gt ((block_gap ne (by simp [Valid]) p).mpr ⟨l,by simp⟩)

#print axioms seat_cross
end R5Pos.VerticalGraph
