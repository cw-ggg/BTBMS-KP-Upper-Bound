import R5PosEnumFinal
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 10000000
noncomputable section
namespace R5Pos.EnumGraph
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO
open OrdinalBridge.TbmsLower.Beyond (seat Brick Bounded Starts Valid row seat_join seat_name
  slide_seat bound_next block_fp repeat_op mass_reach op_le)
open scoped Ordinal
open R5Pos.Enum (Base)
variable {V X Y : Diagram} {m : List Diagram} {a θ : Ordinal.{0}} {F : Base} {b : Brick}

open R5Pos.Enum (later laterD)
open R5Pos.Graph (total)
open R5TRExtraComplete (globalWO)

open OrdinalBridge.TbmsLower.Beyond (decor bound_decor lower_decor)
open VerticalGraph (member_bound small Cross)

structure Controlled (b : Brick) (F : Base)  : Prop extends Match b F where
  closed : ∀ {θ a : Ordinal.{0}}, θ < total → a < total → F.level θ a < total

theorem early (n : ℕ) : Controlled (brick n) (Enum.stage n) :=
  ⟨match_stage n,Enum.closed globalWO n⟩

theorem late (n : ℕ) : Controlled (layers omegaBrick n) (later n) :=
  ⟨layer_match (f:=later) match_omega (fun _ => rfl) n,Enum.later_closed globalWO n⟩

theorem mass_bound (ok : Controlled b F) (ne : X ≠ []) (g : Valid m) (p : Path D (X ++ block b X m)) :
    mass m ≤ R (X ++ block b X m) := by
  apply le_of_forall_lt
  intro t h
  have l := block_fixed ok.toMatch (List.length_pos_iff.mpr ne) g p h
  have u := (F.regular t).strictMono ((show 0 ≤ R X from bot_le).trans_lt (block_strict p))
  exact F.continuous.strictMono.le_apply.trans_lt (u.trans_eq l)

theorem shorter (b : Brick) (X : Diagram) (h : Y ∈ m) : Y.length < (X ++ block b X m).length := by
  induction m using List.reverseRecOn with
  | nil => contradiction
  | append_singleton P A ih =>
    rw [endSeat,List.length_append]
    rcases List.mem_append.mp h with t|t
    · exact (ih t).trans_le (Nat.le_add_right ..)
    obtain rfl := List.mem_singleton.mp t
    simp [seat];omega

theorem member_lt (ok : Controlled b F) (ne : X ≠ []) (g : Valid m) (p : Path D (X ++ block b X m))
    (h : Y ∈ m) : R Y < R (X ++ block b X m) := by
  apply ((member_bound h).trans (mass_bound ok ne g p)).lt_of_ne
  exact fun e => (shorter b X h).ne (congrArg List.length (TR.same_rank (g Y h) p e))

theorem block_gap (ok : Controlled b F) (ne : X ≠ []) (g : Valid m) (p : Path D (X ++ block b X m)) :
    R (X ++ block b X m) < total ↔ R X < total ∧ ∀ T ∈ m, R T < total := by
  refine ⟨fun h => ⟨(block_strict p).trans h,fun _ t => (member_lt ok ne g p t).trans h⟩,?_⟩
  rintro ⟨h,v⟩
  have u := bounded ok.toMatch m g (List.length_pos_iff.mpr ne) p (a:=R X) (F.regular _).strictMono.le_apply
  exact u.trans_lt (ok.closed (small v) (Vertical.add_one globalWO h))

theorem block_ne (ok : Controlled b F) (ne : X ≠ []) (g : Valid m) (p : Path D (X ++ block b X m)) :
    R (X ++ block b X m) ≠ total := by
  intro e
  exact e.not_lt ((block_gap ok ne g p).mpr ⟨(block_strict p).trans_eq e,fun _ t => (member_lt ok ne g p t).trans_eq e⟩)

theorem inputs (ne : X ≠ []) (q : Path D Y) (p : Path D (decor X (asBrick b m) Y)) :
    R X < R (decor X (asBrick b m) Y) ∧ R Y < R (decor X (asBrick b m) Y) := by
  have h : Starts (asBrick b m) id := fun _ p => ⟨_,block_strict (b:=b) (m:=m) p,le_rfl⟩
  have a := lower_decor (show Order.IsNormal id from Order.IsNormal.id) h (List.length_pos_iff.mpr ne) q p
  refine ⟨(block_strict (b:=b) (m:=m) (p.trans (Path.append _ _))).trans_le (Star.down p (Path.append _ _)),a.lt_of_ne ?_⟩
  intro e
  have t := congrArg List.length (TR.same_rank q p e)
  have u := List.length_pos_iff.mpr ne
  simp only [decor,List.length_append,List.length_map] at t;omega

theorem decor_gap (ok : Controlled b F) (ne : X ≠ []) (g : Valid m) (q : Path D Y) (p : Path D (decor X (asBrick b m) Y)) :
    R (decor X (asBrick b m) Y) < total ↔ R X < total ∧ R Y < total ∧ ∀ T ∈ m, R T < total := by
  have u := inputs ne q p
  have v : Path D (X ++ block b X m) := p.trans (Path.append _ _)
  have t : R (X ++ block b X m) ≤ R (decor X (asBrick b m) Y) := Star.down p (Path.append _ _)
  refine ⟨fun h => ⟨u.1.trans h,u.2.trans h,((block_gap ok ne g v).mp (t.trans_lt h)).2⟩,?_⟩
  rintro ⟨a,b,c⟩
  have add := Ordinal.isPrincipal_add_omega0_opow total
  rw [show ω ^ total = total from Deep.epsilon globalWO] at add
  have h := add a (Deep.omega_power globalWO b)
  have r := bound_decor (F.regular _) (bounded ok.toMatch m g) (List.length_pos_iff.mpr ne) q p
    (a:=R X) (F.regular _).strictMono.le_apply
  exact r.trans_lt (ok.closed (small c) h)

theorem decor_ne (ok : Controlled b F) (ne : X ≠ []) (g : Valid m) (q : Path D Y) (p : Path D (decor X (asBrick b m) Y)) :
    R (decor X (asBrick b m) Y) ≠ total := by
  intro e
  have u := inputs ne q p
  have v : Path D (X ++ block b X m) := p.trans (Path.append _ _)
  have t : R (X ++ block b X m) ≤ R (decor X (asBrick b m) Y) := Star.down p (Path.append _ _)
  exact e.not_lt ((decor_gap ok ne g q p).mpr ⟨u.1.trans_eq e,u.2.trans_eq e,
    fun _ h => (member_lt ok ne g v h).trans_le (t.trans_eq e)⟩)

theorem tail_cross (ok : Controlled b F) (ne : X ≠ []) (g : Valid m) (q : Path D Y) (p : Path D (decor X (asBrick b m) Y))
    (ny : Y ≠ []) (h : Cross (decor X (asBrick b m) Y)) : Cross Y := by
  have e : (decor X (asBrick b m) Y).dropLast = decor X (asBrick b m) Y.dropLast := by
    rw [decor,List.dropLast_append_of_ne_nil (by simp [ny]),←List.map_dropLast];rfl
  have u := p.next 0 ((sound030.ofPath p).always _)
  rw [IBLP.zero,e] at u
  have l := h.1
  rw [e] at l
  obtain ⟨a,b,c⟩ := (decor_gap ok ne g (q.next 0 ((sound030.ofPath q).always _)) u).mp l
  exact ⟨b,le_of_not_gt fun t => h.2.not_gt ((decor_gap ok ne g q p).mpr ⟨a,t,c⟩)⟩

#print axioms block_ne
#print axioms decor_ne
#print axioms tail_cross
end R5Pos.EnumGraph
