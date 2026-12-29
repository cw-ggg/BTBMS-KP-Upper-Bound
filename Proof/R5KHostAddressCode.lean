import R5KFairOrdinarySource

/-! 下降树的逐行坐标。投影次序只限制后继的高度，分支顺序仍按整个数字。 -/
set_option autoImplicit false
noncomputable section
namespace R5KHostAddress
open Ordinal OneY.PairPTO OneY.PairPTO.ACA.Geo
open R5KClosure (len digit lab)
open scoped Ordinal Classical
abbrev O := Ordinal.{0}

def base (α : O) := ω ^ Order.succ α
def room (α : O) := base α + ω

theorem base_large (α : O) : ω ≤ base α := by
  simpa only [base,opow_one] using opow_le_opow_right omega0_pos (show (1 : O) ≤ Order.succ α by simp)

variable (q : ℕ → O)

def start (α : O) : ℕ → O := Nat.rec 0 (fun i b => b + if q i < α then room (q i) else 0)

theorem early (α : O) (i : ℕ) : start q α i < base α := by
  induction i with
  | zero => exact omega0_pos.trans_le (base_large _)
  | succ i ih =>
    change start q α i + (if q i < α then room (q i) else 0) < base α
    split
    · rename_i h
      have u := (isNormal_opow one_lt_omega0).strictMono (Order.succ_lt_succ h)
      have p := isPrincipal_add_omega0_opow (Order.succ α)
      exact p ih (p u ((base_large _).trans_lt u))
    simpa using ih

theorem later (α : O) {i j : ℕ} (h : i < j) (l : q i < α) :
    start q α i + room (q i) ≤ start q α j := by
  have a : Monotone (start q α) := monotone_nat_of_le_succ fun k => le_self_add
  exact (show start q α i + room (q i) = start q α (i+1) by simp [start,l]).le.trans (a h)

def read (x : ℕ) : ℕ → ℕ → O → O := Nat.rec (fun _ α => base α + x)
  (fun _ go i α => start q α (digit x i) + go (i+1) (q (digit x i)))

def Down (x i m : ℕ) (α : O) := (0 < m → q (digit x i) < α) ∧
  ∀ j, i ≤ j → j+1 < i+m → q (digit x (j+1)) < q (digit x j)

variable {q} {x y i m n : ℕ} {α : O}

theorem Down.tail (d : Down q x i (m+1) α) : Down q x (i+1) m (q (digit x i)) :=
  ⟨fun _ => d.2 i le_rfl (by omega),fun j u v => d.2 j (by omega) (by omega)⟩

theorem fits (d : Down q x i m α) : read q x m i α < room α := by
  induction m generalizing i α with
  | zero => exact add_lt_add_right (natCast_lt_omega0 x) _
  | succ m ih =>
    have z := (add_lt_add_right (ih d.tail) (start q α (digit x i))).trans_le
      (later q α (Nat.lt_succ_self _) (d.1 (by omega)))
    exact (z.trans (early ..)).trans_le le_self_add

theorem child (d : Down q x i (m+1) α) : read q x (m+1) i α < base α := by
  exact ((add_lt_add_right (fits d.tail) (start q α (digit x i))).trans_le
    (later q α (Nat.lt_succ_self _) (d.1 (by omega)))).trans (early ..)

theorem splitDigit (d : Down q x i m α) {k : ℕ} (a : k < m) (b : k < n)
    (e : ∀ j, j < k → digit x (i+j) = digit y (i+j)) (l : digit x (i+k) < digit y (i+k)) :
    read q x m i α < read q y n i α := by
  induction k generalizing m n i α with
  | zero =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact ((add_lt_add_right (fits d.tail) (start q α (digit x i))).trans_le
      (later q α l (d.1 (by omega)))).trans_le le_self_add
  | succ k ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have t := ih d.tail (Nat.lt_of_succ_lt_succ a) (Nat.lt_of_succ_lt_succ b)
      (fun j v => by rw [show i+1+j = i+(j+1) by omega]; exact e (j+1) (by omega))
      (by rw [show i+1+k = i+(k+1) by omega]; exact l)
    simp only [read]
    rw [← show digit x i = digit y i from e 0 (by omega)]
    exact add_lt_add_right t _

theorem extension (d : Down q x i m α) (e : ∀ j, j < n → digit x (i+j) = digit y (i+j))
    (l : n < m ∨ m = n ∧ x < y) : read q x m i α < read q y n i α := by
  induction n generalizing m i α with
  | zero =>
    cases m with
    | zero => exact add_lt_add_right (Nat.cast_lt.mpr (by omega : x < y)) _
    | succ m => exact (child d).trans_le le_self_add
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have t := ih d.tail (fun j v => by rw [show i+1+j = i+(j+1) by omega]; exact e (j+1) (by omega))
        (by omega)
      simp only [read]
      rw [← show digit x i = digit y i from e 0 (by omega)]
      exact add_lt_add_right t _

end R5KHostAddress
