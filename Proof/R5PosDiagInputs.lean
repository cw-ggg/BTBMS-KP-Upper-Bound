import R5PosDiagTotal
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
open OrdinalBridge.TbmsLower.Beyond (asBrick decor bounded bound_decor block_strict block_fixed endSeat)

theorem mass_bound (ne : X ≠ []) (g : Valid P₀) (p : Path D (X ++ TbmsLower.Beyond.block X P₀)) :
    mass P₀ ≤ R (X ++ TbmsLower.Beyond.block X P₀) := by
  apply le_of_forall_lt
  intro t h
  have l := block_fixed (List.length_pos_iff.mpr ne) g p h
  have u := (phi_normal t).strictMono ((show 0 ≤ R X from bot_le).trans_lt (block_strict p))
  exact TbmsLower.Beyond.diag_normal.strictMono.le_apply.trans_lt (u.trans_eq l)

theorem member_bound (h : Y ∈ P₀) : R Y ≤ mass P₀ := by
  induction P₀ with
  | nil => contradiction
  | cons A P ih =>
    rw [mass]
    rcases List.mem_cons.mp h with rfl|t
    · exact (Ordinal.right_le_opow _ Ordinal.one_lt_omega0).trans le_self_add
    exact (ih t).trans le_add_self

theorem shorter (X : Diagram) (h : Y ∈ P₀) : Y.length < (X ++ TbmsLower.Beyond.block X P₀).length := by
  induction P₀ using List.reverseRecOn with
  | nil => contradiction
  | append_singleton P A ih =>
    rw [endSeat,List.length_append]
    rcases List.mem_append.mp h with t|t
    · exact (ih t).trans_le (Nat.le_add_right ..)
    obtain rfl := List.mem_singleton.mp t
    simp [seat];omega

theorem member_lt (ne : X ≠ []) (g : Valid P₀) (p : Path D (X ++ TbmsLower.Beyond.block X P₀))
    (h : Y ∈ P₀) : R Y < R (X ++ TbmsLower.Beyond.block X P₀) := by
  apply ((member_bound h).trans (mass_bound ne g p)).lt_of_ne
  exact fun e => (shorter X h).ne (congrArg List.length (TR.same_rank (g Y h) p e))

theorem small (h : ∀ T ∈ P₀, R T < total) : mass P₀ < total := by
  induction P₀ with
  | nil => exact Vertical.pos globalWO
  | cons A P ih =>
    have add := Ordinal.isPrincipal_add_omega0_opow total
    rw [show ω ^ total = total from Deep.epsilon globalWO] at add
    exact add (Deep.omega_power globalWO (h A List.mem_cons_self)) (ih fun _ t => h _ (List.mem_cons_of_mem _ t))

theorem block_gap (ne : X ≠ []) (g : Valid P₀) (p : Path D (X ++ TbmsLower.Beyond.block X P₀)) :
    R (X ++ TbmsLower.Beyond.block X P₀) < total ↔ R X < total ∧ ∀ T ∈ P₀, R T < total := by
  refine ⟨fun h => ⟨(block_strict p).trans h,fun _ t => (member_lt ne g p t).trans h⟩,?_⟩
  rintro ⟨h,v⟩
  have u := bounded _ g (List.length_pos_iff.mpr ne) p (a:=R X) (phi_normal _).strictMono.le_apply
  exact u.trans_lt (Vertical.closed globalWO (Vertical.add_one globalWO (small v)) (Vertical.add_one globalWO h))

theorem block_ne (ne : X ≠ []) (g : Valid P₀) (p : Path D (X ++ TbmsLower.Beyond.block X P₀)) :
    R (X ++ TbmsLower.Beyond.block X P₀) ≠ total := by
  intro e
  exact e.not_lt ((block_gap ne g p).mpr ⟨(block_strict p).trans_eq e,fun _ t => (member_lt ne g p t).trans_eq e⟩)

theorem decor_gap (ne : X ≠ []) (g : Valid P₀) (q : Path D Y) (p : Path D (decor X (asBrick P₀) Y)) :
    R (decor X (asBrick P₀) Y) < total ↔ R X < total ∧ R Y < total ∧ ∀ T ∈ P₀, R T < total := by
  have u := LimitGraph.inputs ne q p
  have v : Path D (X ++ TbmsLower.Beyond.block X P₀) := p.trans (Path.append _ _)
  have t : R (X ++ TbmsLower.Beyond.block X P₀) ≤ R (decor X (asBrick P₀) Y) := Star.down p (Path.append _ _)
  refine ⟨fun h => ⟨u.1.trans h,u.2.trans h,((block_gap ne g v).mp (t.trans_lt h)).2⟩,?_⟩
  rintro ⟨a,b,c⟩
  have add := Ordinal.isPrincipal_add_omega0_opow total
  rw [show ω ^ total = total from Deep.epsilon globalWO] at add
  have h := add a (Deep.omega_power globalWO b)
  have r := bound_decor (phi_normal _) (bounded _ g) (List.length_pos_iff.mpr ne) q p
    (a:=R X) (phi_normal _).strictMono.le_apply
  exact r.trans_lt (Vertical.closed globalWO (Vertical.add_one globalWO (small c)) h)

theorem decor_ne (ne : X ≠ []) (g : Valid P₀) (q : Path D Y) (p : Path D (decor X (asBrick P₀) Y)) :
    R (decor X (asBrick P₀) Y) ≠ total := by
  intro e
  have u := LimitGraph.inputs ne q p
  have v : Path D (X ++ TbmsLower.Beyond.block X P₀) := p.trans (Path.append _ _)
  have t : R (X ++ TbmsLower.Beyond.block X P₀) ≤ R (decor X (asBrick P₀) Y) := Star.down p (Path.append _ _)
  exact e.not_lt ((decor_gap ne g q p).mpr ⟨u.1.trans_eq e,u.2.trans_eq e,
    fun _ h => (member_lt ne g v h).trans_le (t.trans_eq e)⟩)

def Cross (X : Diagram) := R X.dropLast < total ∧ total ≤ R X

theorem tail_cross (ne : X ≠ []) (g : Valid P₀) (q : Path D Y) (p : Path D (decor X (asBrick P₀) Y))
    (ny : Y ≠ []) (h : Cross (decor X (asBrick P₀) Y)) : Cross Y := by
  have e : (decor X (asBrick P₀) Y).dropLast = decor X (asBrick P₀) Y.dropLast := by
    rw [decor,List.dropLast_append_of_ne_nil (by simp [ny]),←List.map_dropLast];rfl
  have u := p.next 0 ((sound030.ofPath p).always _)
  rw [IBLP.zero,e] at u
  have l := h.1
  rw [e] at l
  obtain ⟨a,b,c⟩ := (decor_gap ne g (q.next 0 ((sound030.ofPath q).always _)) u).mp l
  exact ⟨b,le_of_not_gt fun t => h.2.not_gt ((decor_gap ne g q p).mpr ⟨a,t,c⟩)⟩

#print axioms block_ne
#print axioms decor_ne
#print axioms tail_cross
end R5Pos.VerticalGraph
