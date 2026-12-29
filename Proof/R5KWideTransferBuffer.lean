import R5KWideTransferGame

/-! 在一张母表中预留有限次任意控制点折返所需的空位。 -/
set_option autoImplicit false
noncomputable section
namespace R5KWideTransfer
open R5KLowerRestart Route FairRun R5KFullRoute OmegaY.PTO.Gap Ordinal
variable {Q : Declared.Order} {S : Finset (Row Q)} {n : ℕ}

def gap (m n : ℕ) := (m+1)^n

theorem positive (m n : ℕ) : 0 < gap m n := Nat.pow_pos (Nat.succ_pos _)

theorem next (m n : ℕ) : gap m (n+1) = m * gap m n + gap m n := by
  rw [gap,gap,pow_succ',Nat.succ_mul]

theorem room {x : Row Q} (h : x ∈ S) : index S x < S.card := by
  classical
  letI := Q.wo
  exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨x,h,fun l =>
    (lt_irrefl _) ((typein_lt_typein (Prior Q)).mpr l)⟩)

structure Buffer (S : Finset (Row Q)) (n : ℕ) where
  pos : Row Q → ℕ
  stop : ℕ
  base : ∀ x ∈ S, n + gap S.card n ≤ pos x
  apart : ∀ x ∈ S, ∀ y ∈ S, Prior Q x y → pos x + gap S.card n ≤ pos y
  endLt : ∀ x ∈ S, pos x < stop

def initial (S : Finset (Row Q)) (n : ℕ) : Buffer S n where
  pos x := n + gap S.card n + index S x * gap S.card n
  stop := n + gap S.card n + S.card * gap S.card n
  base _ _ := Nat.le_add_right ..
  apart x hx y _ l := by
    have t := Nat.mul_le_mul_right (gap S.card n) (Nat.succ_le_of_lt (index_inc hx l))
    rw [Nat.succ_mul] at t; omega
  endLt _ h := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (room h) (positive ..)) _

namespace Buffer

def read (b : Buffer S n) : Table S n where
  slot x := mother.slot (b.pos x)
  tip := mother.slot b.stop
  inner x h y k l := by
    have u := b.apart x h y k l
    have v := positive S.card n
    have w := b.base x h
    exact mother.uniform (by omega) (by omega)
  last x h := mother.uniform (le_trans (Nat.le_add_right ..) (b.base x h)) (b.endLt _ h)

def shift (b : Buffer S (n+1)) (c x : Row Q) : ℕ := by
  classical
  exact if Prior Q x c then b.pos x else
    (b.pos c - S.card * gap S.card n) + index S x * gap S.card n

variable (b : Buffer S (n+1)) (c : Row Q) (hc : c ∈ S)

theorem stops (h : c ∈ S) (x : Row Q) (k : x ∈ S) : b.shift c x < b.pos c := by
  classical
  have u := b.base c h
  rw [next] at u
  unfold shift
  split
  next l => have := b.apart x k c h l; have := positive S.card (n+1); omega
  have := Nat.mul_lt_mul_of_pos_right (room k) (positive S.card n)
  omega

def turn (hc : c ∈ S) : Buffer S n where
  stop := b.pos c
  pos := b.shift c
  base x h := by
    classical
    have a := b.base x h
    have d := b.base c hc
    rw [next] at a d
    unfold shift; split <;> omega
  apart x hx y hy l := by
    classical
    letI := Q.wo
    unfold shift
    split
    next m =>
      split
      · have := b.apart x hx y hy l; rw [next] at this; omega
      · have := b.apart x hx c hc m; rw [next] at this; omega
    next m =>
      split
      next k => exact (m ((typein_lt_typein _).mp
        (((typein_lt_typein _).mpr l).trans ((typein_lt_typein _).mpr k)))).elim
      have a := Nat.mul_le_mul_right (gap S.card n) (Nat.succ_le_of_lt (index_inc hx l))
      rw [Nat.succ_mul] at a; omega
  endLt := b.stops c hc

theorem fixed {x : Row Q} (k : Prior Q x c) : (b.turn c hc).read.slot x = b.read.slot x := by
  classical
  simp only [turn,read,shift,if_pos k]

theorem left {x : Row Q} (h : x ∈ S) : (b.turn c hc).read.slot x ≤ b.read.slot x := by
  letI := Q.wo
  rcases trichotomous (r:=Prior Q) x c with l | rfl | l
  · exact (b.fixed c hc l).le
  · exact ((b.turn x hc).read.last _ h).lt.le
  exact ((b.turn c hc).read.last _ h).lt.le.trans (b.read.inner c hc x h l).lt.le

end Buffer
#print axioms Buffer.turn
end R5KWideTransfer
