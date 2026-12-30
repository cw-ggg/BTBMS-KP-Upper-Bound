import R5PosZetaGraph
/-! 任意可达尾图接于有限层图块后的双向判别。 -/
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
open OrdinalBridge.TbmsLower.Ladder (decor bound_decor bounded lower_decor Starts block_fixed block_strict)
open OrdinalBridge.TbmsLower (phi phi_normal)
variable {m : ℕ}

theorem starts (m : ℕ) : Starts m (phi ((m : Ordinal)+1)) := by
  intro V l p
  have pos : (m : Ordinal.{0})+1 ≠ 0 := (Order.lt_succ (m : Ordinal.{0})).ne_bot
  rw [TbmsLower.phi_pos_eq pos]
  have h : R (V ++ TbmsLower.Ladder.block V m) ∈ Set.range (Ordinal.derivFamily (TbmsLower.lower (m+1))) := by
    rw [Ordinal.mem_range_derivFamily (f:=TbmsLower.lower _) (fun i => phi_normal i)]
    intro i
    exact TbmsLower.Ladder.fixed_lower (block_fixed l p) (Order.lt_succ_iff.mp i.property)
  obtain ⟨a,e⟩ := h
  exact ⟨a,(block_strict p).trans_eq e.symm,e.le⟩

theorem tail_lt (ne : X ≠ []) (q : Path D Y) (p : Path D (decor X m Y)) :
    R Y < R (decor X m Y) := by
  have h := lower_decor (phi_normal _) (starts m) (List.length_pos_iff.mpr ne) q p
  apply ((phi_normal _).strictMono.le_apply.trans h).lt_of_ne
  intro e
  have l := congrArg List.length (TR.same_rank q p e)
  simp only [decor,List.length_append,List.length_map,TbmsLower.Ladder.len] at l;omega

theorem base_lt (p : Path D (decor X m Y)) : R X < R (decor X m Y) :=
  (block_strict (p.trans (Path.append _ _))).trans_le (Star.down p (Path.append _ _))

theorem decor_gap (ne : X ≠ []) (q : Path D Y) (p : Path D (decor X m Y)) :
    R (decor X m Y) < total ↔ R X < total ∧ R Y < total := by
  refine ⟨fun h => ⟨(base_lt p).trans h,(tail_lt ne q p).trans h⟩,?_⟩
  rintro ⟨a,b⟩
  have add := Ordinal.isPrincipal_add_omega0_opow total
  rw [show ω ^ total = total from Deep.epsilon globalWO] at add
  have l := add a (Deep.omega_power globalWO b)
  have r := bound_decor (phi_normal _) (bounded m) (List.length_pos_iff.mpr ne) q p
    (a:=R X) (phi_normal _).strictMono.le_apply
  have t := Zeta.closed globalWO (m+1) l
  rw [Nat.cast_succ] at t
  exact r.trans_lt t

theorem decor_ne (ne : X ≠ []) (q : Path D Y) (p : Path D (decor X m Y)) :
    R (decor X m Y) ≠ total := by
  intro e
  exact (ne_of_lt ((decor_gap ne q p).mpr
    ⟨(base_lt p).trans_eq e,(tail_lt ne q p).trans_eq e⟩)) e

theorem transfer (ne : X ≠ []) (q : Path D Y) (p : Path D (decor X m Y))
    (lo : R (decor X m Y).dropLast < total) (hi : total ≤ R (decor X m Y)) :
    Y ≠ [] ∧ R Y.dropLast < total ∧ total ≤ R Y := by
  have ny : Y ≠ [] := by
    rintro rfl
    simp only [decor,List.map_nil,List.append_nil] at lo hi p
    exact (barrier p lo hi ne).2 m rfl
  have e : (decor X m Y).dropLast = decor X m Y.dropLast := by
    rw [decor,List.dropLast_append_of_ne_nil (by simp [ny]),←List.map_dropLast];rfl
  have u := p.next 0 ((sound030.ofPath p).always _)
  rw [IBLP.zero,e] at u
  rw [e] at lo
  have h := (decor_gap ne (q.next 0 ((sound030.ofPath q).always _)) u).mp lo
  exact ⟨ny,h.2,le_of_not_gt fun b => hi.not_gt ((decor_gap ne q p).mpr ⟨h.1,b⟩)⟩

#print axioms decor_gap
#print axioms decor_ne
#print axioms transfer
end R5Pos.ZetaGraph
