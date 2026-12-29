import R5TbmsFloor

/-! The two greatest labels of a noninitial tower stage can be recovered by
    addition after placing the rank of the penultimate label. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R5Tbms
open IBLP IBLP.WF030 IBLP.Shift Ordinal TBMS.PTO OneY.PairPTO
open More (RoomAt)
open scoped Ordinal
noncomputable section
variable {n : ℕ} {α β : Ordinal.{0}} {Y : Diagram}

theorem add_four : ω+ω+ω+R four = R four := by
  rw [YNext.one]
  have fixed := seed_fixed (s:=1) (by decide)
  have p : IsPrincipal (· + ·) (seedRank 2) := by
    rw [←fixed];exact isPrincipal_add_omega0_opow _
  have lo : 1 < seedRank 2 := (Order.one_le_iff_ne_zero.mpr
    (bot_le.trans_lt (seedRank_strict (show 0 < 1 by decide))).ne').trans_lt
      (seedRank_strict (by decide))
  have h : (ω : Ordinal.{0}) < seedRank 2 :=
    (opow_one ω).symm.trans_lt (((isNormal_opow one_lt_omega0).strictMono lo).trans_eq fixed)
  exact p.add_eq_right (p (p h h) h)

theorem space (hn : 1 ≤ n) : ω+ω+ω+(R four+1)+1 < Tower.rank n := by
  rw [←add_assoc,add_four]
  exact first_room.trans_le (Tower.increasing.monotone hn)

def iterPower (α : Ordinal.{0}) : ℕ → Ordinal.{0} := Nat.rec α (fun _ b => ω ^ b)

def ceiling (n : ℕ) : Ordinal.{0} := ⨆ i, iterPower (Tower.rank n) i

section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {j k : ℕ}

theorem lower (h : RoomAt W α) (le : β ≤ α) : RoomAt W β := by
  intro C g
  obtain ⟨S,a,b,c⟩ := h C g
  exact ⟨S,a,b,c.down le⟩

theorem place_power (step : L j k) (r : RoomAt W α) (i : ℕ) : RoomAt W (iterPower α i) := by
  induction i with
  | zero => exact r
  | succ i ih => exact ih.power step

theorem place_stage (hn : 1 ≤ n) (T : Static (Tower.rel n) ((· < ·) : X → X → Prop))
    (step : Tower.rel n j k) : RoomAt T (Tower.rank n) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  letI : IsWellOrder ℕ (Fair.Lt (Tower.rel n)) := Tower.wo (n+1)
  have eq : Tower.rank (n+1) = typein (Tower.rel (n+1)) 0 + 1 + 1 := by
    change type (Fair.Lt (Tower.rel n)) = _
    rw [Fair.type_eq,R4Tbms.fair_height];rfl
  have h : typein (Tower.rel (n+1)) 0 + 1 < Tower.rank (n+1) := by
    rw [eq];exact Order.lt_succ _
  rw [eq]
  exact ((RoomAt.height_of T h).add (.one step)).add (.one step)

end

theorem grove_static {Z : Type} {R' : Z → Z → Prop} [w : IsWellOrder Z R']
    (hn : 1 ≤ n) (T : Static (Tower.rel n) R') (ha : α < ceiling n) (g : Grove.Built α Y) :
    R Y < typein R' T.p := by
  letI o := IsWellOrder.linearOrder R'
  letI wf : WellFoundedLT Z := ⟨w.wf⟩
  obtain ⟨_,_,_,_,_,_,s,f⟩ := Grove.levels T (space hn)
  obtain ⟨i,hi⟩ := Ordinal.lt_iSup_iff.mp ha
  have a := lower (place_power s.step (place_stage hn T s.step) i) hi.le
  obtain ⟨p,m,t,r⟩ := g
  have h : RoomAt T (R Y) := fun C e => (r.board s f a C e).close s f e p
  exact Order.succ_le_iff.mp (h.add (.one s.step)).bound

def endpoint (n : ℕ) : Ordinal.{0} := typein (Tower.rel (n+1)) 0

theorem endpoint_lt (n : ℕ) : endpoint n < Tower.rank (n+1) := typein_lt_type _ _

theorem built (hn : 1 ≤ n) (ha : α < ceiling n) (g : Grove.Built α Y) : R Y < endpoint n := by
  letI : IsWellOrder ℕ (Fair.Lt (Tower.rel n)) := Tower.wo (n+1)
  exact grove_static hn (Fair.witness (Tower.rel n)) ha g

theorem crowned (hn : 1 ≤ n) (ha : α < ceiling n) (c : Grove.Crowned α Y) : R Y ≤ endpoint n := by
  cases c with
  | close r e v g p =>
    rw [expand_lim (sound030.ofPath p) (by rw [Grove.crownAt,lead,lastLine];exact Nat.zero_lt_succ _)]
    apply Ordinal.iSup_le_iff.mpr
    intro i
    rw [Grove.crown_op p]
    exact (built hn ha (Grove.joint_built p r e v g (i+1))).le

theorem stage_lt (hn : 1 ≤ n) : Tower.rank n < ceiling n := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  letI : IsWellOrder ℕ (Fair.Lt (Tower.rel n)) := Tower.wo (n+1)
  have pos := Tower.start.symm.trans_lt (Tower.increasing (show 0 < n+1 by omega))
  have lim := isSuccLimit_opow_left isSuccLimit_omega0 (omega0_pos.trans pos).ne'
  have h : typein (Fair.Lt (Tower.rel n)) 1 < ω ^ Tower.rank (n+1) :=
    (typein_lt_type _ _).trans_le ((isNormal_opow one_lt_omega0).strictMono.le_apply)
  apply lt_of_lt_of_le _ (Ordinal.le_iSup (iterPower (Tower.rank (n+1))) 1)
  have e : Tower.rank (n+1) = Order.succ (typein (Fair.Lt (Tower.rel n)) 1) := Fair.type_eq _
  exact e.trans_lt (lim.succ_lt h)

theorem grove_one (hn : 1 ≤ n) (ha : α ≤ Tower.rank n) :
    (∀ Y, Grove.Built α Y → R Y < endpoint n) ∧ (∀ Y, Grove.Crowned α Y → R Y ≤ endpoint n) :=
  ⟨fun _ => built hn (ha.trans_lt (stage_lt hn)),fun _ => crowned hn (ha.trans_lt (stage_lt hn))⟩

theorem point_two : R Grove.point < Tower.rank 2 :=
  ((grove_one (n:=1) le_rfl (YNext.one.trans_le Tower.bms_bound)).2 _ Grove.point_crowned).trans_lt
    (endpoint_lt _)

#print axioms add_four
#print axioms place_stage
#print axioms grove_static
#print axioms built
#print axioms crowned
#print axioms grove_one
#print axioms point_two
end
end OrdinalBridge.TbmsLower.Higher.Multi.R5Tbms
