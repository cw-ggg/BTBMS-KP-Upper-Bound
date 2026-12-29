import R5TbmsPool

/-! Arbitrary continuations from the first point of a completed moving crown. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R5Tbms
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Nested
open More (RoomAt)
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {k q j n t : ℕ} {C : Env X}
  {V B Y A : Diagram} {ρ : ℕ → ℕ} {m o : Key} {α : Ordinal.{0}} {G : Next.Root}

def Reusable (G : Next.Root) := ∀ V, 0 < List.length V → Path IBLP.D (V ++ G.body V.length) →
    Grove.Crowned (R V) (V ++ G.body V.length)

theorem reopen_levels [IsWellOrder ℕ L] (W : Static L ((· < ·) : X → X → Prop))
    (ha : R four + R four < type L) :
    ∃ k q ρ j n, Next.Setup W k q ρ j n ∧ (∀ G, Reusable G → Next.Fund G W k q) ∧
      typein L n = price (ω+1) := by
  have w := four_facts.1
  have p := four_facts.2.1
  have one := one_lt_omega0.trans w
  have a : ω+ω+ω+(R four+1)+1 < type L := by
    rw [←add_assoc,add_four,add_assoc]
    exact (add_lt_add_right (p one one) _).trans ha
  obtain ⟨k,q,ρ,δ,j,n,s,f,hn⟩ := exact_levels W a
  let b := R four+1+1
  have l : b + ω + 1 < type L := by
    unfold b
    rw [add_assoc (R four), add_assoc (R four), add_assoc (R four)]
    exact (add_lt_add_right (p (p (p one one) w) one) _).trans ha
  obtain ⟨z,hz⟩ := typein_surj L l
  obtain ⟨y,hy⟩ := typein_surj L ((Order.lt_succ (b+ω)).trans l)
  have low (i : ℕ) : b+(i : Ordinal.{0}) < typein L y :=
    (add_lt_add_right (natCast_lt_omega0 i) _).trans_eq hy.symm
  choose σ eq using fun i => typein_surj L ((low i).trans (typein_lt_type _ _))
  have inc : Scale L n σ := by
    constructor
    · apply (typein L).injective
      rw [eq,Nat.cast_zero,add_zero,hn]
    intro u v h
    apply (typein_lt_typein L).mp
    rw [eq,eq];exact add_lt_add_right (Nat.cast_lt.mpr h) _
  have kj : L k j := _root_.trans s.lo (_root_.trans s.scale.top s.hi)
  have pay : Pays W j epsilon := by
    intro x S a ss r
    exact s.pay ss (fun _ t => W.weaken (r _ t) kj)
  exact ⟨j,n,σ,y,z,⟨pay,s.step,inc,fun i => (typein_lt_typein _).mp ((eq i).trans_lt (low i)),
    (typein_lt_typein _).mp (hy.trans_lt ((Order.lt_succ _).trans_eq hz.symm))⟩,
    fun _ r => fund_crown s f r,by rw [hz,price,←add_assoc]⟩

inductive Reopen (α : Ordinal.{0}) : Next.Root → Key → ℕ → Diagram → Prop
  | seed {G : Next.Root} {V : Diagram} : Path IBLP.D V → 0 < List.length V → R V ≤ α → Reopen α G Nested.blank 0 V
  | init {G : Next.Root} {V : Diagram} : Reopen α G Nested.blank 0 V →
      Reopen α G ⟨V.length+1,[]⟩ (V.length+1) (V ++ G.body V.length)
  | next {G : Next.Root} {m o : Key} {t : ℕ} {V B : Diagram} : Reopen α G m t V →
      (Global m t V.length o B ∨ ∃ P a b d, Use m P a b d ∧ Local P a b d t V.length o B) →
      Reopen α G o (V.length+1) (V ++ B)
  | restart {G H : Next.Root} {m : Key} {t : ℕ} {V Y : Diagram} : Reopen α G m t V → Reusable G → Path IBLP.D V →
      Path IBLP.D Y → 0 < Y.length → R Y ≤ R V → Reopen α H Nested.blank 0 Y

theorem Reopen.board [IsWellOrder ℕ L] (s : Next.Setup W k q ρ j n)
    (f : ∀ G, Reusable G → Next.Fund G W k q) (a : RoomAt W α) (r : Reopen α G m t V) :
    ∀ C, Fits W C W.p → Further.Board G W k q ρ j C m t V := by
  induction r with
  | seed _ l b => exact fun _ g => Further.Board.seed s (lower a b) l g
  | init _ h => exact fun _ g => (h _ g).init s g
  | next _ u h => exact fun _ g => (h _ g).more s g u
  | restart _ r p _ l b h =>
    have u : RoomAt W (R _) := fun C g => (h C g).close s (f _ r) g p
    exact fun _ g => Further.Board.seed s (lower u b) l g

theorem Reopen.static {Z : Type} {R' : Z → Z → Prop} [w : IsWellOrder Z R']
    (hn : 1 ≤ n) (T : Static (Tower.rel n) R') (ha : α < ceiling n)
    (r : Reopen α G m t V) (g : Reusable G) (p : Path IBLP.D V) : R V < typein R' T.p := by
  letI o := IsWellOrder.linearOrder R'
  letI wf : WellFoundedLT Z := ⟨w.wf⟩
  obtain ⟨_,_,_,_,_,s,f,_⟩ := reopen_levels T (double.trans_le (Tower.increasing.monotone hn))
  obtain ⟨i,hi⟩ := Ordinal.lt_iSup_iff.mp ha
  have a := lower (place_power s.hi (place_stage hn T s.hi) i) hi.le
  have h : RoomAt T (R V) := fun C e => (r.board s f a C e).close s (f _ g) e p
  exact Order.succ_le_iff.mp (h.add (.one s.hi)).bound

theorem Reopen.bound (hn : 1 ≤ n) (ha : α < ceiling n)
    (r : Reopen α G m t V) (g : Reusable G) (p : Path IBLP.D V) : R V < endpoint n := by
  letI : IsWellOrder ℕ (Fair.Lt (Tower.rel n)) := Tower.wo (n+1)
  exact r.static hn (Fair.witness (Tower.rel n)) ha g p

theorem reusable_packet : Reusable crownRoot := fun _ => step_crown

#print axioms reopen_levels
#print axioms Reopen.bound
end
end OrdinalBridge.TbmsLower.Higher.Multi.R5Tbms
