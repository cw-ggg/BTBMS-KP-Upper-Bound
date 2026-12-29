import R5KLowerRestartHistory

/-! The price ordering is inherited from BTBMS.Key. Equality forgets the
history. An admissible bound on a witness is checked afresh for each use. -/
set_option autoImplicit false
namespace R5KLowerRestart
open BTBMS QB QB.History QB.History.Phys

@[ext] structure Price where
  key : Key
  gen : ∃ i, Certificate i key

namespace Price
variable {p q : Price} {i j : ℕ}

def FitsAt (i : ℕ) (p : Price) := Certificate i p.key

theorem FitsAt.mono (h : FitsAt i p) (l : i ≤ j) : FitsAt j p := Certificate.mono h l

theorem keyOf (h : FitsAt i p) : relKey i (decode i p.key) = key p := (Certificate.scope h).read

noncomputable instance : LinearOrder Price := LinearOrder.lift' key fun _ _ e => Price.ext e

instance : Countable Price := by
  let f (p : Price) : List (ℕ × ℕ × Option Label) := Scan.gword p.key
  exact Function.Injective.countable (f := f) fun _ _ e => Price.ext (Scan.gword_injective e)

def move (f : ℕ → ℕ) (hf : StrictMono f) (p : Price) : Price :=
  ⟨rename f p.key, by obtain ⟨i,h⟩ := p.gen; exact ⟨f i,h.move hf (fun _ l => hf l)⟩⟩

theorem move_strict {f : ℕ → ℕ} (hf : StrictMono f) : StrictMono (move f hf) :=
  fun _ _ h => strict hf h

theorem move_fits {f : ℕ → ℕ} (hf : StrictMono f) (h : FitsAt i p) : FitsAt (f i) (move f hf p) :=
  Certificate.move h hf fun _ l => hf l

def lift (c d : ℕ) := move (shift c d) (fun _ _ => shift_strict c d _ _)

theorem lift_mono (c d : ℕ) : Monotone (lift c d) :=
  (move_strict (f := shift c d) (fun _ _ => shift_strict c d _ _)).monotone

theorem lift_fixed (h : FitsAt i p) (d : ℕ) : lift i d p = p := by
  apply Price.ext
  exact ((Certificate.scope h).eq (f := shift i d) (g := id)
    (fun a l => if_neg l.not_ge)).trans (unit _)

@[simp] theorem lift_zero (c : ℕ) : lift c 0 p = p := by
  apply Price.ext
  change rename (shift c 0) p.key = _
  rw [show shift c 0 = id by funext i; simp [shift],unit]

def top : Price := ⟨R5KLowerGap.top, 0, .initial⟩
def mark : Price := ⟨R5KLowerGap.mark, 0, .helper 3 (by decide) (by decide)⟩
def help : Price := ⟨R5KLowerGap.Helpers.fee, 0, .helper 2 (by decide) (by decide)⟩
def low : Price := ⟨relKey 1 (R5KLowerGap.price 1 1),0,.helper 1 (by decide) (by decide)⟩
def rung (n : ℕ) : Price := ⟨R5KLowerGap.J n,0,.rung n⟩

theorem top_fits (i : ℕ) : FitsAt i top := Certificate.initial.mono (Nat.zero_le _)
theorem mark_fits (i : ℕ) : FitsAt i mark :=
  (Certificate.helper 3 (by decide) (by decide)).mono (Nat.zero_le _)
theorem help_fits (i : ℕ) : FitsAt i help :=
  (Certificate.helper 2 (by decide) (by decide)).mono (Nat.zero_le _)
theorem low_fits (i : ℕ) : FitsAt i low :=
  (Certificate.helper 1 (by decide) (by decide)).mono (Nat.zero_le _)
theorem rung_fits (n i : ℕ) : FitsAt i (rung n) := (Certificate.rung n).mono (Nat.zero_le _)

theorem low_help : low < help := by change low.key < help.key; decide +kernel
theorem help_mark : help < mark := R5KLowerGap.Helpers.cheaper.1
theorem mark_top : mark < top := R5KLowerGap.Helpers.cheaper.2
end Price
end R5KLowerRestart
