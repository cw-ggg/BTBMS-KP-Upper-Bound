import R5KHostAddressCode

/-! 为全数域保护程序构造有界的逐行坐标，包括未激活码与同词异码。 -/
set_option autoImplicit false
noncomputable section
namespace R5KHostAddress
open Ordinal OneY.PairPTO OneY.PairPTO.ACA Geo Calibration
open R5KClosure (len digit lab)
open scoped Ordinal Classical

structure Chart (r : ℕ → ℕ → Prop) (α : O) where
  loc : ℕ → O
  bound : ∀ x, loc x < α
  asc : ∀ {x y}, r x y → loc x < loc y

variable {α β : O} {r : ℕ → ℕ → Prop}

def Chart.rank (o : IsWellOrder ℕ r) : Chart r (@type _ r o) := by
  letI := o
  exact ⟨typein r,typein_lt_type _,fun t => (typein_lt_typein _).mpr t⟩

theorem Chart.le (c : Chart r α) (o : IsWellOrder ℕ r) : @type _ r o ≤ α := by
  letI := o
  have h (x) : typein r x ≤ c.loc x := by
    induction x using o.wf.induction with
    | h x ih =>
      apply le_of_forall_lt
      intro i l
      obtain ⟨y,rfl⟩ := typein_surj r (l.trans (typein_lt_type _ _))
      have s := (typein_lt_typein r).mp l
      exact (ih y s).trans_lt (c.asc s)
  apply le_of_forall_lt
  intro i l
  obtain ⟨x,rfl⟩ := typein_surj r l
  exact (h x).trans_lt (c.bound x)

def width (α : O) := ω + room α

def guard (c : Chart r α) (p : ℕ → Prop)
    (ok : ∀ x, p x → ∀ j, j+1 < len x → r (lab (digit x (j+1))) (lab (digit x j))) :
    Chart (GuardKB.Lt p len digit) (width α) := by
  let q := fun i => c.loc (lab i)
  have d (x) (t : p x) : Down q x 0 (len x) α :=
    ⟨fun _ => c.bound _,fun j _ b => c.asc (ok _ t j (by omega))⟩
  refine ⟨fun x => if p x then ω + read q x (len x) 0 α else x,fun x => ?_,?_⟩
  · split
    · exact add_lt_add_right (fits (d x (by assumption))) _
    exact (natCast_lt_omega0 x).trans_le le_self_add
  intro x y l
  rcases l with ⟨a,b⟩|⟨a,b,h⟩
  · rw [if_neg a]
    split
    · exact (natCast_lt_omega0 x).trans_le le_self_add
    exact Nat.cast_lt.mpr (b.resolve_left (by assumption))
  rw [if_pos a,if_pos b]
  apply add_lt_add_right
  rcases h with ⟨k,v,t,e,l⟩|⟨e,l⟩
  · exact splitDigit (d x a) v t (by simpa using e) (by simpa using l)
  exact extension (d x a) (by simpa using e) l

theorem closed (fix : ω ^ β = β) (b : ω < β) (l : α < β) : width α < β := by
  have p := isPrincipal_add_omega0_opow β
  rw [fix] at p
  have s : Order.succ α < β := by rw [Order.succ_eq_add_one]; exact p l (one_lt_omega0.trans b)
  have t : base α < β := ((isNormal_opow one_lt_omega0).strictMono s).trans_eq fix
  exact p b (p t b)

set_option maxHeartbeats 1600000 in
def direct (B : Presentation) (P : Raw.Pred) :
    Chart (Raw.compare B P RawModel.standardModel) (width B.otp) := by
  apply guard (Chart.rank B.wo) (Raw.active B P RawModel.standardModel)
  intro x a i h
  have l : standard (indexOf B.index) (lab (digit x (i+1))) (lab (digit x i)) := a.2 i h
  rwa [standard_order] at l

end R5KHostAddress
