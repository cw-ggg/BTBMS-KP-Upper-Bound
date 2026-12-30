import R5PosLimitWindow
/-! 任意有限列二周期座位与可达外尾的统一判别。 -/
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 25000000
noncomputable section
namespace R5Pos.LimitGraph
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
open OrdinalBridge.TbmsLower.Beyond (asBrick decor bounded bound_decor lower_decor Starts block_strict)

theorem block_gap (ne : X ≠ []) (g : Valid P₀) (l : mass P₀ < ω*ω)
    (p : Path D (X ++ TbmsLower.Beyond.block X P₀)) :
    R X < total ↔ R (X ++ TbmsLower.Beyond.block X P₀) < total := by
  refine ⟨fun h => ?_,fun h => (block_strict p).trans h⟩
  have u := bounded _ g (List.length_pos_iff.mpr ne) p (a:=R X) (phi_normal _).strictMono.le_apply
  have t : R X + 1 < total := (Order.succ_le_iff.mpr (Limit.above _)).trans_lt (Limit.strict globalWO h)
  exact u.trans_lt (Limit.closed globalWO (small l) t)

theorem inputs (ne : X ≠ []) (q : Path D Y) (p : Path D (decor X (asBrick P₀) Y)) :
    R X < R (decor X (asBrick P₀) Y) ∧ R Y < R (decor X (asBrick P₀) Y) := by
  have h : Starts (asBrick P₀) id := fun _ p => ⟨_,block_strict p,le_rfl⟩
  have a := lower_decor (show Order.IsNormal id from Order.IsNormal.id) h (List.length_pos_iff.mpr ne) q p
  refine ⟨(block_strict (p.trans (Path.append _ _))).trans_le (Star.down p (Path.append _ _)),a.lt_of_ne ?_⟩
  intro e
  have t := congrArg List.length (TR.same_rank q p e)
  have u := List.length_pos_iff.mpr ne
  simp only [decor,List.length_append,List.length_map] at t;omega

theorem decor_gap (ne : X ≠ []) (g : Valid P₀) (l : mass P₀ < ω*ω)
    (q : Path D Y) (p : Path D (decor X (asBrick P₀) Y)) :
    R (decor X (asBrick P₀) Y) < total ↔ R X < total ∧ R Y < total := by
  have u := inputs ne q p
  refine ⟨fun h => ⟨u.1.trans h,u.2.trans h⟩,?_⟩
  rintro ⟨a,b⟩
  have add := Ordinal.isPrincipal_add_omega0_opow total
  rw [show ω ^ total = total from Deep.epsilon globalWO] at add
  have h := add a (Deep.omega_power globalWO b)
  have r := bound_decor (phi_normal _) (bounded _ g) (List.length_pos_iff.mpr ne) q p
    (a:=R X) (phi_normal _).strictMono.le_apply
  exact r.trans_lt (Limit.closed globalWO (small l) h)

theorem decor_ne (ne : X ≠ []) (g : Valid P₀) (l : mass P₀ < ω*ω)
    (q : Path D Y) (p : Path D (decor X (asBrick P₀) Y)) :
    R (decor X (asBrick P₀) Y) ≠ total := by
  intro e
  have u := inputs ne q p
  exact (ne_of_lt ((decor_gap ne g l q p).mpr ⟨u.1.trans_eq e,u.2.trans_eq e⟩)) e

#print axioms decor_gap
#print axioms decor_ne
end R5Pos.LimitGraph
