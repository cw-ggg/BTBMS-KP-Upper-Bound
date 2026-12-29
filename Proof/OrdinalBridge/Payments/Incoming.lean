import OrdinalBridge.TreeProjection

/-! Horizontal payments with one digit per possible incoming column.
The final digit is always the actual degree, including after copying. -/
set_option autoImplicit false
namespace WeakRelay.LinkFair.Incoming
open OmegaY YNext.TreeBook
open Projection (Walk text cost)
noncomputable section
open scoped Classical
variable {K n m c j x y u r d i v : ℕ} {F G : Frame} {s a : Row}
  {L M : List ℕ} {z : ℕ → List ℕ}

def pack (K : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pack K f n * (K+1) + f n

theorem pack_mono {f g : ℕ → ℕ} (h : ∀ i, i<n → f i ≤ g i) :
    pack K f n ≤ pack K g n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [pack,pack]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (ih fun i l => h i (by omega))) (h _ (Nat.lt_succ_self _))

theorem pack_lt {f g : ℕ → ℕ} (b : ∀ i, f i ≤ K) (l : c<n)
    (h : ∀ i, i<c → f i ≤ g i) (q : f c < g c) : pack K f n < pack K g n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pack,pack]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|t
    · exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (pack_mono h)) q
    have w := Nat.mul_le_mul_right (K+1) (ih t)
    rw [Nat.succ_mul] at w
    have := b n
    omega

def digit (K : ℕ) (F : Frame) (x : ℕ) (s : Row) (y : ℕ) : ℕ :=
  if h : ∃ d, d≤K ∧ Adj F y s d ∧ Branch F y s x then h.choose else 0

theorem digit_le (K F x s y) : digit K F x s y ≤ K := by
  unfold digit
  split
  · rename_i h; exact h.choose_spec.1
  omega

theorem digit_eq (o : Sound F K) (l : y<F.width) (t : Adj F y s d) (e : Branch F y s x) :
    digit K F x s y = d := by
  obtain ⟨i,b,w⟩ := o.follow l t.leaf
  have h : ∃ i, i≤K ∧ Adj F y s i ∧ Branch F y s x := ⟨i,b,w,e⟩
  rw [digit,dif_pos h]
  exact h.choose_spec.2.1.unique t o.toOrdered l

def load (K : ℕ) (F : Frame) (x : ℕ) (s : Row) := pack K (digit K F x s) (x+1)

theorem residue (o : Sound F K) (l : x<F.width) (t : Adj F x s d) :
    load K F x s % (K+1) = d := by
  have e := digit_eq o l t (Or.inl rfl)
  have h := digit_le K F x s x
  rw [load,pack,Nat.mul_add_mod_self_right,e,Nat.mod_eq_of_lt (by omega)]

local notation "G₀" => extend F c a j
local notation "M₀" => move F c a j
local notation "B₀" => Branch F c a

/-- No old incoming digit increases. In particular an outside arrow reaching
exactly the split point can disappear from the right copy. -/
theorem digit_move (p : Push F K c a j) (l : x<F.width) (s : Row) (y : ℕ) :
    digit K G₀ x (M₀ x s) y ≤ digit K F x s y := by
  unfold digit
  split
  case isFalse => exact Nat.zero_le _
  rename_i h
  obtain ⟨_,t,e⟩ := h.choose_spec
  have pair : Branch F y s x ∧ M₀ y s = M₀ x s := by
    rcases e with rfl|e
    · exact ⟨.inl rfl,rfl⟩
    by_cases u : M₀ x s = a
    · have v : ¬B₀ x := by
        intro v
        rw [Push.act v] at u
        exact skip_ne _ _ _ u
      rw [Push.keep v] at u
      subst s
      rw [Push.keep v] at e
      have q := Push.head e
      have w : ¬B₀ y := fun f => v (p.sends f q le_rfl)
      exact ⟨.inr q,(Push.keep w).trans (Push.keep v).symm⟩
    obtain ⟨r,f,q,t'⟩ := p.real e u
    obtain rfl := (Push.mono F c a j x).injective t'
    exact ⟨.inr f,q.symm⟩
  have ly : y<F.width := pair.1.elim (fun e => e.symm ▸ l) (fun e => (p.base.shape e).1.trans l)
  have leaf : In F y s := by
    have r := t.leaf
    rw [←pair.2] at r
    rcases Push.info.mp r with ⟨q,e⟩|⟨r,f,g⟩
    · rw [Push.act q] at e
      exact (skip_ne _ _ _ e).elim
    exact (Push.mono F c a j y).injective g ▸ f
  obtain ⟨i,_,w⟩ := p.base.follow ly leaf
  have u := p.adjacent w
  rw [pair.2] at u
  exact (t.unique u p.sound.toOrdered ly).le.trans (digit_eq p.base ly w pair.1).ge

theorem load_move (p : Push F K c a j) (l : x<F.width) (s : Row) :
    load K G₀ x (M₀ x s) ≤ load K F x s := pack_mono (fun y _ => digit_move p l s y)

/-- The master's digit drops strictly. All earlier digits survive unchanged
or decrease, regardless of jumps in later columns. -/
theorem load_fresh (p : Push F K c a j) (b : B₀ x) : load K G₀ x a < load K F x a := by
  have l := (p.valid b).1
  have cx : c≤x := b.elim Eq.le (fun e => (p.base.shape e).1.le)
  apply pack_lt (digit_le K G₀ x a) (Nat.lt_succ_of_le cx)
  · intro y y0
    unfold digit
    split
    case isFalse => exact Nat.zero_le _
    rename_i h
    obtain ⟨_,w,e⟩ := h.choose_spec
    have old : F.arrow a y x := Push.head (e.resolve_left (by omega))
    have ly := y0.trans p.source
    obtain ⟨i,_,t⟩ := p.base.follow ly (p.base.shape old).2.2.1
    have f := p.adjacent t
    rw [Push.keep (p.out y0)] at f
    exact (w.unique f p.sound.toOrdered ly).le.trans (digit_eq p.base ly t (.inr old)).ge
  obtain ⟨i,_,w⟩ := p.base.follow p.source p.room.leaf
  have fresh : Branch G₀ c a x := b.imp_right Push.held
  rw [digit_eq p.sound p.source (p.fresh (.inl rfl)) fresh,digit_eq p.base p.source w b]
  exact w.maximal p.room p.cap

#print axioms load_fresh
#print axioms load_move
#print axioms residue
end
end WeakRelay.LinkFair.Incoming
