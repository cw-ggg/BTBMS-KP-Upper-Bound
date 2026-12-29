import OrdinalBridge.Cap.FruitLevels

/-! One endpoint for arbitrary finite nesting from a bounded family of reachable diagrams. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.More
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section
variable {δ : Bands}
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j t u a b h n : ℕ} {C : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ}
variable {α β : Ordinal.{0}} {D : Trail}


theorem RoomAt.mass_bound (l : L j n) (h : ∀ Y ∈ D, RoomAt W (R Y)) : RoomAt W (mass D) := by
  induction D with
  | nil => exact .zero
  | cons Y D ih =>
    rw [mass]
    exact (ih fun _ h' => h _ (List.mem_cons_of_mem _ h')).add ((h _ (List.mem_cons_self ..)).power l)

/-- An arbitrary finite nesting of packets, with a derivation for every decoration. -/
inductive Seeded (α : Ordinal.{0}) : Diagram → Prop
  | seed {Y : Diagram} : Path IBLP.D Y → R Y ≤ α → Seeded α Y
  | nil : Seeded α []
  | join {D : Trail} : D ≠ [] → (∀ Y ∈ D, Seeded α Y) → Path IBLP.D (blocks D) → Seeded α (blocks D)
  | lower {Y V : Diagram} : Seeded α V → Path IBLP.D Y → R Y ≤ R V → Seeded α Y

theorem Seeded.path (g : Seeded α Y) : Path IBLP.D Y := by
  cases g with
  | nil => exact Path.ofPrefix List.nil_prefix
  | seed p _ | join _ _ p | lower _ p _ => exact p

variable [IsWellOrder ℕ L]

theorem Seeded.room (o : Setup W k q ρ δ j n) (seed : RoomAt W α) (g : Seeded α Y) : RoomAt W (R Y) := by
  induction g with
  | nil => rw [rank_empty];exact .zero
  | join ne h p ih => exact place o (fun _ ht => (h _ ht).path) ne (RoomAt.mass_bound o.step ih) p
  | seed _ l =>
    intro C g
    obtain ⟨S,gs,bs,ss⟩ := seed C g
    exact ⟨S,gs,bs,ss.down l⟩
  | lower _ _ l ih =>
    intro C g
    obtain ⟨S,gs,bs,ss⟩ := ih C g
    exact ⟨S,gs,bs,ss.down l⟩

theorem RoomAt.height_of (W : Static L ((· < ·) : X → X → Prop)) (h : α+1 < type L) : RoomAt W α := by
  obtain ⟨n,hn⟩ := typein_surj L h
  obtain ⟨j,hj⟩ := typein_surj L ((Order.lt_succ α).trans h)
  have jn := (typein_lt_typein L).mp (hj.trans_lt ((Order.lt_succ _).trans_eq hn.symm))
  intro C g
  obtain ⟨a,b,ga,gb,ab,bp⟩ := Higher.pair (W.initial n) jn g
  exact ⟨{a,b},by simp [All,ga,gb],by simp [Below,W.valid bp,W.valid (W.trans ab bp)],height ab hj.ge⟩

theorem static_seeded {Z : Type} {R' : Z → Z → Prop} [w : IsWellOrder Z R']
    (W : Static L R') (ha : ω+ω+(R four+1)+1 < type L) (h : α+1 < type L) (g : Seeded α Y) :
    R Y ≤ typein R' W.p := by
  letI o := IsWellOrder.linearOrder R'
  letI wf : WellFoundedLT Z := ⟨w.wf⟩
  obtain ⟨_,_,_,_,_,_,s⟩ := levels W ha
  exact (g.room s (RoomAt.height_of W h)).bound

theorem uniform_seeded (ha : α < type Before) : ∃ n, ∃ β < Tower.rank (n+1), ∀ Y, Seeded α Y → R Y ≤ β := by
  have l : R four < type Before := YNext.one.trans_lt strict_bounds.1
  have o := one_lt_omega0.trans Tower.omega_lt
  have h := delta_add (delta_add (delta_add Tower.omega_lt Tower.omega_lt) (delta_add (l.trans_eq native_delta) o)) o
  obtain ⟨n,hn⟩ := Tower.exists_gt (delta_add h (delta_add (ha.trans_eq native_delta) o))
  letI : IsWellOrder ℕ (Fair.Lt (Tower.rel n)) := Tower.wo (n+1)
  let W := Fair.witness (Tower.rel n)
  exact ⟨n,_,typein_lt_type _ W.p,fun _ g => static_seeded W (le_self_add.trans_lt hn) (le_add_self.trans_lt hn) g⟩

abbrev Grown := Seeded 0

theorem uniform : ∃ n, ∃ β < Tower.rank (n+1), ∀ Y, Grown Y → R Y ≤ β :=
  uniform_seeded ((omega0_pos.trans Tower.omega_lt).trans_eq native_delta.symm)

theorem Grown.lt (g : Grown Y) : R Y < type Before := by
  obtain ⟨n,_,l,h⟩ := uniform
  exact (((h _ g).trans_lt l).trans (Tower.below _)).trans_eq native_delta.symm

#print axioms Seeded.room
#print axioms static_seeded
#print axioms uniform_seeded
#print axioms uniform
#print axioms Grown.lt
end
end OrdinalBridge.TbmsLower.Higher.Multi.More
