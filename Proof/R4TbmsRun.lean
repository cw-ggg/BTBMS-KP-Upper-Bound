import R4TbmsScale

/-! Build open paths with a choice of the first or third line as exit. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R4Tbms
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section
open More (Setup RoomAt Bands Entry ValidTail Trail)
variable {δ : Bands}
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j t u a b h : ℕ} {C : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ}
variable {m P o F : Key} {d c i : ℕ}
variable {β : Ordinal.{0}}

variable {α : Ordinal.{0}} {n : ℕ}

/-- The packet with empty decoration may expose its starred point to the next control. -/
inductive Run (α : Ordinal.{0}) : Key → ℕ → Diagram → Prop
  | seed {V : Diagram} : Path IBLP.D V → 0 < V.length → R V ≤ α → Run α Nested.blank 0 V
  | init {V : Diagram} : Run α Nested.blank 0 V →
      Run α ⟨V.length+1,[]⟩ (V.length+1) (Further.sprout V)
  | next {m o : Key} {t : ℕ} {V B : Diagram} : Run α m t V →
      (Global m t V.length o B ∨ ∃ P a b d, Use m P a b d ∧ Local P a b d t V.length o B) →
      Run α o (V.length+1) (V ++ B)
  | pack {m o : Key} {a b t : ℕ} {V : Diagram} : Run α m t V → Entry m t a b V.length o →
      Run α o (V.length+3) (V ++ Reach.pack a b V.length)

variable {cut : Ordinal.{0}}

def Built (α : Ordinal.{0}) (V : Diagram) := Path IBLP.D V ∧ ∃ m t, Run α m t V

theorem Run.board [IsWellOrder ℕ L] (s : Setup W k q ρ δ j n)
    (h : RoomAt W α) (r : Run α m t V) : ∀ C, Fits W C W.p → Board δ W k q ρ j C m t V := by
  induction r with
  | seed _ l v =>
    intro C g
    refine Board.seed s ?_ l g
    intro D e
    obtain ⟨S,a,b,c⟩ := h D e
    exact ⟨S,a,b,c.down v⟩
  | init _ ih => exact fun C g => (ih C g).init s g
  | next _ u ih => exact fun C g => (ih C g).more s g u
  | pack _ ent ih =>
    intro C g
    refine (ih C g).bundle s g ent (P:=[[]]) (shift:=2) ?_ (by simp) (.inr ⟨rfl,rfl⟩) ?_
    · simp only [ValidTail,List.forall_mem_singleton];exact Path.ofPrefix List.nil_prefix
    rw [More.mass,More.mass,rank_empty,opow_zero,zero_add];exact .one s.step

theorem static_built {Z : Type} {R' : Z → Z → Prop} [w : IsWellOrder Z R'] [IsWellOrder ℕ L]
    (W : Static L R') (ha : ω+β+ω+ω+(R four+1)+1 < type L) (h : α+1 < type L)
    (gate : Fence cut β) (g : Built α Y) (lt : R Y < cut) : R Y ≤ typein R' W.p := by
  letI o := IsWellOrder.linearOrder R'
  letI wf : WellFoundedLT Z := ⟨w.wf⟩
  obtain ⟨_,_,_,_,_,_,s,f,b⟩ := levels W ha
  obtain ⟨p,m,t,r⟩ := g
  have u : RoomAt W (R Y) := fun C e => (r.board s (RoomAt.height_of W h) C e).close s
    (fun _ p l g => (gate _ p l g).trans b) f e p lt
  exact u.bound

/-- Once the global exceptions are paid, the same finite level handles
    every run below the chosen cut, including all local uses of the third line. -/
theorem uniform (ha : α < type Before) (hb : β < type Before) (gate : Fence cut β) :
    ∃ n, ∃ γ < Tower.rank (n+1), ∀ Y, Built α Y → R Y < cut → R Y ≤ γ := by
  have l : R four < type Before := YNext.one.trans_lt strict_bounds.1
  have o := one_lt_omega0.trans Tower.omega_lt
  have h := delta_add (delta_add (delta_add (delta_add (delta_add Tower.omega_lt
    (hb.trans_eq native_delta)) Tower.omega_lt) Tower.omega_lt) (delta_add (l.trans_eq native_delta) o)) o
  obtain ⟨n,hn⟩ := Tower.exists_gt (delta_add h (delta_add (ha.trans_eq native_delta) o))
  letI : IsWellOrder ℕ (Fair.Lt (Tower.rel n)) := Tower.wo (n+1)
  let W := Fair.witness (Tower.rel n)
  exact ⟨n,_,typein_lt_type _ W.p,fun _ g lt => static_built W (le_self_add.trans_lt hn)
    (le_add_self.trans_lt hn) gate g lt⟩

#print axioms Run.board
#print axioms static_built
#print axioms uniform
end
end OrdinalBridge.TbmsLower.Higher.Multi.R4Tbms
