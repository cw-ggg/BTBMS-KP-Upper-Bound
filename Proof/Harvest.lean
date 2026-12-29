import SlabBoard

/-! The two-level scale of Reach suffices, with the first four high levels reserved. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Further
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested Next
open More (RoomAt)
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {k q j n t : ℕ} {C : Env X}
  {V B Y A : Diagram} {ρ : ℕ → ℕ} {m o : Key} {G : Root} {α : Ordinal.{0}}

theorem levels [IsWellOrder ℕ L] (W : Static L ((· < ·) : X → X → Prop))
    (ha : ω+ω+(R four+1)+1 < type L) :
    ∃ k q ρ j n, Setup W k q ρ j n ∧ Fund root W k q ∧ R four ≤ typein L j := by
  obtain ⟨k,q,ρ,r,j,n,pay,lo,g,hi,jn,h⟩ := Reach.levels W ha
  have q1 : L q (r 1) := by rw [←g.low.base];exact g.below _ _
  have inner : Inner W k q ρ ⟨r 0,r 1⟩ (r 2) (r 3) :=
    ⟨pay,lo,⟨g.low,fun i => g.below i 0,g.rise (by decide),q1⟩,g.rise (by decide),g.rise (by decide)⟩
  let σ (i : ℕ) := r (3+i)
  have scale : Scale L (r 3) σ := ⟨rfl,fun h => g.rise (by omega)⟩
  have p : Pays W (r 2) epsilon := by
    intro x S a s e
    exact pay s (fun _ ht => W.weaken (e _ ht) (_root_.trans lo (_root_.trans q1 (g.rise (by decide)))))
  exact ⟨r 2,r 3,σ,j,n,⟨p,inner.step,scale,fun i => hi (3+i),jn⟩,slab_fund inner,h⟩

/-- A run can continue to refer to the first coordinate of the whole five-row block. -/
inductive Run (V : Diagram) : Key → ℕ → Diagram → Prop
  | start : Run V ⟨V.length+1,[]⟩ (V.length+1) (sprout V)
  | next {m o : Key} {t : ℕ} {A B : Diagram} : Run V m t A →
      (Global m t A.length o B ∨ ∃ P a b d, Use m P a b d ∧ Local P a b d t A.length o B) →
      Run V o (A.length+1) (A ++ B)

theorem Run.board [IsWellOrder ℕ L] (s : Setup W k q ρ j n) (l : 0 < V.length) (a : RoomAt W (R V))
    (g : Fits W C W.p) (r : Run V m t A) : Board root W k q ρ j C m t A := by
  induction r with
  | start => exact (Board.seed s a l g).init s g
  | next _ u ih => exact ih.more s g u

/-- Close a supported run and start afresh, with no bound on the number of restarts. -/
inductive Harvest (α : Ordinal.{0}) : Diagram → Prop
  | seed {Y : Diagram} : Path IBLP.D Y → R Y ≤ α → Harvest α Y
  | grow {V Y : Diagram} {m : Key} {t : ℕ} : Harvest α V → 0 < V.length → Run V m t Y →
      Path IBLP.D Y → Harvest α Y
  | lower {V Y : Diagram} : Harvest α V → Path IBLP.D Y → R Y ≤ R V → Harvest α Y

theorem Harvest.path (h : Harvest α V) : Path IBLP.D V := by
  cases h with
  | seed p _ | grow _ _ _ p | lower _ p _ => exact p

theorem Harvest.room [IsWellOrder ℕ L] (s : Setup W k q ρ j n) (f : Fund root W k q)
    (seed : RoomAt W α) (h : Harvest α V) : RoomAt W (R V) := by
  induction h with
  | seed _ l =>
    intro C g
    obtain ⟨S,a,b,c⟩ := seed C g
    exact ⟨S,a,b,c.down l⟩
  | grow _ l r p ih =>
    intro C g
    exact (r.board s l ih g).close s f g p
  | lower _ _ l ih =>
    intro C g
    obtain ⟨S,a,b,c⟩ := ih C g
    exact ⟨S,a,b,c.down l⟩

theorem static_harvest {Z : Type} {R' : Z → Z → Prop} [w : IsWellOrder Z R'] [IsWellOrder ℕ L]
    (W : Static L R') (ha : ω+ω+(R four+1)+1 < type L) (h : α+1 < type L) (g : Harvest α Y) :
    R Y ≤ typein R' W.p := by
  letI o := IsWellOrder.linearOrder R'
  letI wf : WellFoundedLT Z := ⟨w.wf⟩
  obtain ⟨_,_,_,_,_,s,f,_⟩ := levels W ha
  exact (g.room s f (RoomAt.height_of W h)).bound

theorem uniform (ha : α < type Before) : ∃ n, ∃ β < Tower.rank (n+1), ∀ Y, Harvest α Y → R Y ≤ β := by
  have l : R four < type Before := YNext.one.trans_lt strict_bounds.1
  have o := one_lt_omega0.trans Tower.omega_lt
  have h := delta_add (delta_add (delta_add Tower.omega_lt Tower.omega_lt) (delta_add (l.trans_eq native_delta) o)) o
  obtain ⟨n,hn⟩ := Tower.exists_gt (delta_add h (delta_add (ha.trans_eq native_delta) o))
  letI : IsWellOrder ℕ (Fair.Lt (Tower.rel n)) := Tower.wo (n+1)
  let W := Fair.witness (Tower.rel n)
  exact ⟨n,_,typein_lt_type _ W.p,fun _ g => static_harvest W (le_self_add.trans_lt hn) (le_add_self.trans_lt hn) g⟩

theorem Harvest.lt (g : Harvest α V) (ha : α < type Before) : R V < type Before := by
  obtain ⟨n,_,l,h⟩ := uniform ha
  exact (((h _ g).trans_lt l).trans (Tower.below _)).trans_eq native_delta.symm

#print axioms levels
#print axioms Run.board
#print axioms Harvest.room
#print axioms static_harvest
#print axioms uniform
#print axioms Harvest.lt
end
end OrdinalBridge.TbmsLower.Higher.Multi.Further
