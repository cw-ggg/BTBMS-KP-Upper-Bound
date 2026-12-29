import R5KLowerRestart

/-! A legal answer reads only a finite list of actual jobs on the current
register. Different challenges can be answered by different lists. -/
set_option autoImplicit false
noncomputable section
namespace R5KFullRoute
open R5KLowerRestart R5KLowerRestart.Price OmegaY.PTO.Gap
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic R5KLogic

abbrev initial : Stage := FairRun.initial.graph
abbrev Row (Q : Declared.Order) := {x // Descent.inside standard Q.dom x}
abbrev Prior (Q : Declared.Order) (x y : Row Q) : Prop := standard Q.rel x.val y.val

inductive Drop : Stage → ℕ → Stage → ℕ → Prop where
  | stop {G : Stage} {i j : ℕ} : j < i → Drop G i G j
  | wait {G H : Stage} {J : Job} {i j : ℕ} (h : J.Valid G) :
      Drop (Job.issue h) (J.old i) H j → Drop G i H j

/-- Local proof invariant. Only the declared domain is queried. -/
structure Replies (Q : Declared.Order) (R : Row Q → Stage → ℕ → Prop) : Prop where
  start : ∀ x, ∃ H j, Drop initial 1 H j ∧ R x H j
  step : ∀ {x G i}, R x G i → i < G.width → ∀ y, Prior Q y x →
    ∃ H j, Drop G i H j ∧ R y H j

def Handles (Q : Declared.Order) := ∃ R, Replies Q R

abbrev FromTrees := R5KLowerGap.Record.FromTrees Handles

/-- A native price with an independently certified arity and band. -/
structure Ticket (n k : ℕ) where
  price : Price
  fits : FitsAt k price
  high : mark < price
  low : price < rung n

end R5KFullRoute

namespace R5KFullRoute
open R5KLowerRestart R5KLowerRestart.Price
variable {n k i j : ℕ} {G : Stage}

theorem Ticket.paid (t : Ticket n k) (s : k ≤ i+1) (e : Paid G i j (rung n)) :
    Paid G i j t.price := by
  obtain ⟨_,p,r,l,_⟩ := e
  exact ⟨t.fits.mono s,p,r,t.low.le.trans l,t.high⟩

theorem Ticket.job (t : Ticket n k) (s : k ≤ i+1) (e : Paid G i j (rung n)) :
    Job.Valid G ⟨i,j,rung n,[(i,t.price)]⟩ := by
  refine ⟨(R5KLowerGap.between n).1,e,?_⟩
  intro a h
  obtain rfl := List.mem_singleton.mp h
  exact ⟨t.paid s e,t.low⟩
end R5KFullRoute
