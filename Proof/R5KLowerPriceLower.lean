import R5KLowerPriceSpare

/-! Arbitrary prices with finite, common-owner generating histories. -/
set_option autoImplicit false
namespace R5KLowerPrice
open BTBMS QB.History.Phys
variable {u : Nat} {O X Y Z : W} {S : Column} {p : Nat}

theorem mono (v : Nat) : StrictMono (glyph v) := by
  apply strictMono_nat_of_lt_succ
  intro i
  change Tree.cmp compare (glyph v i) (glyph v (i+1)) = .lt
  unfold glyph
  rw [Tree.cmp,Tree.cmpCols]
  suffices e : Tree.cmpCol compare (digits v i) (digits v (i+1)) = .lt by rw [e]; rfl
  cases i with
  | zero =>
    rw [digits,digits]; split
    · simp [repeats,Tree.cmpCol,Tree.cmp_self]
    simp [repeats,List.replicate_succ,Tree.cmpCol,Tree.cmp_self]
  | succ i =>
    by_cases h : i < v
    · rw [prefix_code h.le,prefix_code h]
      simp [Tree.cmpCol,Tree.cmp_self,Nat.compare_eq_lt.mpr (Nat.lt_succ_self i)]
    rw [digits,digits,if_neg h,if_neg (by omega)]
    rw [show i+1-v+2 = i-v+2+1 by omega,repeats,repeats,List.replicate_add (i-v+2) 1]
    exact (Closure.ker_cmpCol_append_left (repeats v (i-v+2)) [] (repeats v 1) |>
      (fun e => by rw [List.append_nil] at e; exact e))

theorem Move.lt (e : Move u X Y) : Tree.node Y < Tree.node X := by
  cases e with
  | @act D A V op =>
    change Tree.cmpCols compare (D ++ V) (D ++ [A]) = .lt
    rw [Closure.ker_cmpCols_append_left]
    cases op with
    | erase => rfl
    | @cut P R c a b n _ _ _ lt =>
      obtain ⟨t,G,e⟩ := firstRow (u:=u) (D:=D) (P:=P) (c:=c) (a:=b) (n:=n)
      have low : Tree.cmp compare (glyph (host u D) b) (glyph (host u D) a) = .lt := mono _ lt
      rw [e,Tree.cmpCols,Closure.ker_cmpCol_append_left]
      simp [pivot,Tree.cmpCol,low]

theorem run_le (e : Run u X Y) : Tree.node Y ≤ Tree.node X := by
  induction e with
  | nil => exact le_rfl
  | cons e _ ih => exact ih.trans e.lt.le

def key (u : Nat) (X : W) := relKey u (.node X)

theorem compare_iff (g : Run u Z X) (h : Run u Z Y) :
    key u Y < key u X ↔ ∃ T, Run u X T ∧ Move u T Y := by
  unfold key
  rw [relKey_lt_iff]
  constructor
  · intro lt
    rcases comparable g h with p|p
    · exact p.last.resolve_left (fun e => lt.ne (by rw [e]))
    exact (not_le_of_gt lt (run_le p)).elim
  rintro ⟨_,a,b⟩
  exact b.lt.trans_le (run_le a)

/-- D_u(tau+) is supplied to the comparison as a formal inner word.
No physical realization of this word in the chosen shell is required. -/
def single (u k : Nat) : W := [[(u,glyph (u+1) 0)],[(u+1,glyph (u+2) k)]]

def top (u : Nat) := single u (u+2+6)

def History (u : Nat) (X : W) := Run u (top u) X

theorem single_heads (u k : Nat) : Heads u (single u k) := by
  rintro (_|_|i) A h
  · simp [single] at h; subst A; exact ⟨_,_,rfl⟩
  · simp [single] at h; subst A; exact ⟨_,_,rfl⟩
  simp [single] at h

theorem lower (A : Stable O S p) (g : History O.length X) (h : History O.length Y)
    (lt : key O.length Y < key O.length X) (std : IsStd (frame O S p X)) :
    NonemptyReach (frame O S p X) (out O S p Y) := by
  obtain ⟨_,r,e⟩ := (compare_iff g h).mp lt
  have path := run_exec r A std
  exact path.then_pos (e.extend A (run_heads (QB.History.Path.trans g r) (single_heads _ _)) (path.std std))
