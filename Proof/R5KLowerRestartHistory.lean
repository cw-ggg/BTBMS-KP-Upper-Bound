import R5KLowerRestartKey

/-! 甲 §§2.1, 2.4, 3.1. Take an entire finite generation history over a finite
alphabet, including letters that vanish before the final word is printed. -/
set_option autoImplicit false
namespace R5KLowerRestart
open BTBMS R5KLowerGap
namespace Inner
-- 0 = f, 1,...,i are labels, i+1,...,i+5 are z,h,h₁,h₂,τ.
abbrev Row := List (ℕ × ℕ)
abbrev Word := List Row

noncomputable def scan : Row → Row → Row
  | [], _ => []
  | R, [] => R
  | a::R, b::Q => if a.2 < b.2 then scan R (b::Q) else
      if a.2 = b.2 then scan R Q else scan (a::R) Q
termination_by R Q => R.length + Q.length

def push (c d : ℕ) (R : Row) : Row := R.map fun e => (QB.shift c d e.1, e.2)

-- W contains the dummy root at position 0. A cut at its right neighbour
-- always consumes the dummy, even when its new letter is f.
noncomputable def blocks (W : Word) (c : ℕ) (Q : Row) (n : ℕ) : Word :=
  let l := W.length-c
  let U := if c = 0 then [] else scan (W.getD c []) Q
  (List.range n).flatMap fun r =>
    (push c (r*l) Q ++ push c ((r+1)*l) U) :: (W.drop (c+1)).map (push c ((r+1)*l))

inductive History (i : ℕ) : Word → Prop where
  | start : History i [[],[(0,i+5)]]
  | drop {W R} : History i (W ++ [R]) → 2 ≤ W.length → History i W
  | cut {W P c a B b n} : History i (W ++ [P ++ (c,a)::B]) → c < W.length →
      b < a → (∀ x ∈ P, x.2 ≤ b) → 0 < n →
      History i (W ++ blocks W c (P ++ [(c,b)]) n)

def letter (i v a : ℕ) : Key :=
  let head : Label × Key := ((true,v), Tree.empty)
  if a = 0 then .node [[head]]
  else if a ≤ i then .node [[head,((false,a-1),.empty)]]
  else .node [List.replicate (a-i+1) head]

def print (i : ℕ) (W : Word) : Key :=
  .node ([((true,0),letter i 1 0)] :: ((W.drop 1).zipIdx 2).map fun r =>
    r.1.map fun e => ((true,e.1+1),letter i r.2 e.2))

end Inner

/-- The first three constructors are explicit abbreviations for the starting
word, the single cut to h₂ with n+1 copies and the three auxiliary prices.
The last rule transports a complete history by a strictly increasing map. -/
inductive Certificate : ℕ → Key → Prop where
  | initial : Certificate 0 top
  | rung (n : ℕ) : Certificate 0 (J n)
  | helper (n : ℕ) : 1 ≤ n → n ≤ 3 → Certificate 0 (relKey 1 (price 1 n))
  | history {i W} : Inner.History i W → Scoped i (Inner.print i W) →
      relKey 0 (price 0 4) ≤ Inner.print i W → Certificate i (Inner.print i W)
  | move {i j k} {f : ℕ → ℕ} : Certificate i k → StrictMono f →
      (∀ x, x < i → f x < j) → Certificate j (rename f k)

theorem Certificate.scope {i k} (h : Certificate i k) : Scoped i k := by
  induction h with
  | initial => rw [top,fixedPrice]; exact closed _
  | rung n => exact closed_J n
  | helper n => rw [fixedPrice]; exact closed _
  | history _ s => exact s
  | move _ _ m ih => exact ih.map m

theorem Certificate.mono {i j k} (h : Certificate i k) (l : i ≤ j) : Certificate j k := by
  simpa only [unit] using h.move strictMono_id (j := j) (fun _ a => a.trans_le l)

end R5KLowerRestart
