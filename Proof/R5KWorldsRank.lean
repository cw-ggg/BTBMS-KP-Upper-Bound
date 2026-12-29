import R5KCollapseBounds

/-! Read ranks in the padded number order and in one fixed birth order. -/
set_option autoImplicit false
namespace R5KWorlds
open R5KCollapse OmegaY.PTO.Gap OneY.PairPTO.Calibration
noncomputable section
variable {n : ℕ} {P : Route n}

def rank (Q : Declared.Order) : ℕ → Ordinal.{0} :=
  @Ordinal.typein _ Q.full.lt Q.full.wo

def index (o : IsWellOrder P.Name (· < ·)) : P.Name → Ordinal.{0} :=
  @Ordinal.typein _ (· < ·) o

theorem increasing (o : IsWellOrder P.Name (· < ·)) : StrictMono (index o) := by
  letI := o
  exact fun _ _ h => (Ordinal.typein_lt_typein _).mpr h

theorem predecessor (Q : Declared.Order) {j : ℕ} {d : Ordinal.{0}}
    (l : d < rank Q j) : ∃ y, Q.full.lt y j ∧ rank Q y = d := by
  letI := Q.full.wo
  obtain ⟨y,h⟩ := Ordinal.typein_surj Q.full.lt (l.trans (Ordinal.typein_lt_type _ _))
  exact ⟨y,(Ordinal.typein_lt_typein _).mp (h.trans_lt l),h⟩

theorem point_bound (Q : Declared.Order) {d : Ordinal.{0}}
    (h : ∀ i, rank Q i ≤ d) : Q.otp ≤ Order.succ d := by
  letI := Q.full.wo
  apply Q.bound.trans
  apply le_of_not_gt
  intro l
  obtain ⟨i,e⟩ := Ordinal.typein_surj Q.full.lt l
  exact (Order.lt_succ d).not_ge (e.symm.trans_le (h i))

theorem strict (Q : Declared.Order) (w : IsWellOrder R4Forest.Below (· < ·))
    {v : P.Name} (h : ∀ i, rank Q i ≤ index (P.order w) v) :
    Q.otp < R4Forest.strictRank w := by
  letI := P.order w
  exact ((point_bound Q h).trans (Order.succ_le_iff.mpr
    (Ordinal.typein_lt_type (· < ·) v))).trans_lt (P.strict w)

#print axioms predecessor
#print axioms strict
end
end R5KWorlds
