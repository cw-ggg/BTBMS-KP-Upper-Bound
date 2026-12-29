import R5KFairMobileCollect
/-! Countable blocks closed under writing and deleting a final base-omega digit. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairMobile
open Function R5KFairCompile R5KLogic R5KLowerGap
open R5KLowerRestart.FairRun (X)
open Ordinal
abbrev om := omega0.{0}
abbrev limitBlock := om ^ om
abbrev Block := Set.Iio limitBlock

theorem inBlock (n : ℕ) : (n : Ordinal) < limitBlock := by
  have h : 1 ≤ om := Order.one_le_iff_ne_zero.mpr omega0_pos.ne'
  exact (natCast_lt_omega0 n).trans_le (by simpa using opow_le_opow_right omega0_pos h)

def blockEnum : ℕ ≃ Block := by
  letI : Countable Block := by
    rw [← Cardinal.mk_le_aleph0_iff,Cardinal.mk_Iio_ordinal]
    simp [limitBlock,om,card_omega0_opow omega0_pos.ne']
  letI := Encodable.ofCountable Block
  letI := Infinite.of_injective (fun i => (⟨_,inBlock i⟩ : Block))
    (fun _ _ e => Nat.cast_injective (congrArg Subtype.val e))
  letI := Denumerable.ofEncodableOfInfinite Block
  exact (Denumerable.eqv Block).symm

structure Key where
  names : List X

def Key.code (u : Key) := toLex (u.names.maximum,u.names)
instance : LinearOrder Key := LinearOrder.lift' Key.code (by
  rintro ⟨a⟩ ⟨b⟩ h; exact congrArg Key.mk (congrArg (fun t => (ofLex t).2) h))

structure Point where
  key : Key
  num : ℕ

def Point.val (p : Point) := (blockEnum p.num).val
def Point.code (p : Point) := toLex (p.key,p.val)
instance : LinearOrder Point := LinearOrder.lift' Point.code (by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  have hx : a = b := congrArg (fun t => (ofLex t).1) h
  have hy : x = y := blockEnum.injective (Subtype.ext (congrArg (fun t => (ofLex t).2) h))
  rw [hx,hy])

namespace Point
variable {p q : Point} {a b : Key} {i j : ℕ}

theorem lt : p < q ↔ p.key < q.key ∨ p.key = q.key ∧ p.val < q.val :=
  Prod.Lex.lt_iff (x := p.code) (y := q.code)

def make (a : Key) {r : Ordinal} (e : r < limitBlock) : Point := ⟨a,blockEnum.symm ⟨r,e⟩⟩
@[simp] theorem val_make (a : Key) {r : Ordinal} (e : r < limitBlock) : (make a e).val = r := by
  simp [make,val]

theorem ext (h : p.key = q.key) (e : p.val = q.val) : p = q := by
  have j := blockEnum.injective (Subtype.ext e : blockEnum p.num = blockEnum q.num)
  cases p; cases q; simp_all only

def first := make ⟨[]⟩ (inBlock 0)

theorem first_le (p : Point) : first ≤ p := by
  by_contra! h
  rcases lt.mp h with h|⟨_,h⟩
  · change p.key.code < (Key.mk []).code at h
    rw [Prod.Lex.lt_iff] at h
    simp [Key.code] at h
  simp [first] at h

theorem write_lt (i : ℕ) (h : p.val < q.val) : om*p.val + i < om*q.val := by
  have t : om*p.val + i < om*Order.succ p.val := by
    rw [mul_succ,add_lt_add_iff_left]; exact natCast_lt_omega0 _
  exact t.trans_le (mul_le_mul_of_nonneg_left (Order.succ_le_of_lt h) (by exact omega0_pos.le))

def push (p : Point) (i : ℕ) := make p.key (r := om*p.val + i) (by
  have t : om*p.val + i < om*Order.succ p.val := by
    rw [mul_succ,add_lt_add_iff_left]; exact natCast_lt_omega0 _
  have e : om*limitBlock = limitBlock := by
    have h := opow_add om 1 om
    rw [one_add_omega0,opow_one] at h
    exact h.symm
  exact t.trans_le ((mul_le_mul_of_nonneg_left (Order.succ_le_of_lt (blockEnum p.num).property)
    (show 0 ≤ om from omega0_pos.le)).trans_eq e))

def pop (p : Point) := make p.key (r := p.val / om) (by
  exact ((le_mul_right _ omega0_pos).trans (mul_div_le _ _)).trans_lt (blockEnum p.num).property)

def digit (p : Point) := (lt_omega0.mp (mod_lt p.val omega0_pos.ne')).choose

theorem digit_spec (p : Point) : p.val % om = p.digit :=
  (lt_omega0.mp (mod_lt p.val omega0_pos.ne')).choose_spec

@[simp] theorem push_val (p : Point) (i : ℕ) : (p.push i).val = om*p.val + i := val_make _ _
@[simp] theorem pop_val (p : Point) : p.pop.val = p.val / om := val_make _ _
@[simp] theorem push_pop (p : Point) : p.pop.push p.digit = p := by
  refine ext rfl ?_; rw [push_val,pop_val,← digit_spec,div_add_mod]
@[simp] theorem pop_push (p : Point) (i : ℕ) : (p.push i).pop = p := by
  refine ext rfl ?_; rw [pop_val,push_val,mul_add_div _ omega0_pos.ne',div_eq_zero_of_lt
    (natCast_lt_omega0 _),add_zero]
@[simp] theorem digit_push (p : Point) (i : ℕ) : (p.push i).digit = i := by
  apply Nat.cast_injective (R := Ordinal)
  rw [← digit_spec,push_val,mul_add_mod_self,mod_eq_of_lt (natCast_lt_omega0 _)]

theorem push_lt : p.push i < q.push j ↔ p < q ∨ p = q ∧ i < j := by
  have inc {u v : Point} {a b : ℕ} (h : u < v) : u.push a < v.push b := by
    rcases lt.mp h with h|⟨e,h⟩
    · exact lt.mpr (.inl h)
    refine lt.mpr (.inr ⟨e,?_⟩)
    rw [push_val,push_val]; exact (write_lt a h).trans_le le_self_add
  rcases lt_trichotomy p q with h|rfl|h
  · exact iff_of_true (inc h) (.inl h)
  · rw [lt]; change p.key < p.key ∨ p.key = p.key ∧ _ ↔ _
    simp [push_val,add_lt_add_iff_left]
  exact iff_of_false (inc h).not_gt (by simp [h.ne',h.not_gt])

def high (n : ℕ) (p : Point) := pop^[n] p
@[simp] theorem high_zero (p : Point) : high 0 p = p := rfl
theorem high_succ (n : ℕ) (p : Point) : high (n+1) p = (high n p).pop := iterate_succ_apply' ..
@[simp] theorem high_key (p : Point) (n : ℕ) : (high n p).key = p.key := by
  induction n with
  | zero => rfl
  | succ n ih => rw [high_succ]; exact ih
@[simp] theorem high_first (n : ℕ) : high n first = first := by
  induction n with
  | zero => rfl
  | succ n ih => rw [high_succ,ih]; refine ext rfl ?_; simp [first]

theorem split_lt (n : ℕ) (p q : Point) : high n p < high n q ↔
    high (n+1) p < high (n+1) q ∨ high (n+1) p = high (n+1) q ∧
      (high n p).digit < (high n q).digit := by
  rw [high_succ,high_succ,← push_lt,push_pop,push_pop]

theorem paste (p q : Point) (n : ℕ) : ∃ r, high n r = q ∧
    ∀ j < n, (high j p).digit = (high j r).digit := by
  induction n generalizing q with
  | zero => exact ⟨q,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨r,e,h⟩ := ih (q.push (high n p).digit)
    refine ⟨r,by rw [high_succ,e,pop_push],fun j l => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp l with l|rfl
    · exact h j l
    rw [e,digit_push]
end Point
end R5KFairMobile
