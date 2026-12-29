import R5KFairOneTestScene
import R5KFairOverflowResult

/-! 固定付款档的精确二择和相邻档位。 -/
set_option autoImplicit false
noncomputable section
namespace R5KFairOneTest
open R5KLowerGap R5KWorlds R5KFairCompile R5KFairBoundary Ordinal OmegaY.PTO.Gap
open R5KFairCheckpoint (Charge Both Cofinal target)
open R5KFairSpan (Charged Gain)
open R5KFairLevels (Force O)
open R5KFairOverflow.Deep (credit cap)
open R5KLowerRestart.FairRun (graph)
open OmegaY.PTO.Gap.Thin GapStudy.Separation
variable {Q : Declared.Order} {o : OrderD} {α : O} {μ : ℕ → O} {n i : ℕ}

theorem exact (b : 15 ≤ n) : (∀ ⦃P j⦄, PairAt o n P j → α ≤ rank P j) ↔
    Force (J n) α ∨ Gain o n α := by
  constructor
  · intro h
    exact (splitFloor h).imp (fun a => Keys.gain a b) (fun a => Old.gain a b)
  rintro (h|h) P j a
  · exact R5KFairCheckpoint.floor h a.1
  exact h.floor a.2

theorem point (b : 15 ≤ n) : ¬PairAt o n Q i ↔
    Force (J n) (Order.succ (rank Q i)) ∨ Gain o n (Order.succ (rank Q i)) := by
  rw [← exact b]
  exact ⟨fun h _ _ p => Order.succ_le_iff.mpr (lt_of_not_ge fun l => h (p.above l)),
    fun h p => (Order.lt_succ _).not_ge (h p)⟩

theorem pays (a : Prices o μ) (n : ℕ) : Force (J (15+n)) (μ n) ∨ Gain o (15+n) (μ n) :=
  (exact (by omega)).mp fun P j => (a.law n P j).mp

theorem upper (a : Boundary o μ) (h : Force (J (15+n)) α ∨ Gain o (15+n) α) : α ≤ μ n := by
  obtain ⟨P,i,_,e⟩ := R5KFairCheckpoint.sourceAt ((a.toPrices.strict n).trans a.low)
  exact ((exact (by omega)).mpr h ((a.law n P i).mpr e.ge)).trans_eq e

theorem gap (a : Boundary o μ) (n k : ℕ) : μ n * omega0 ^ (k : O) ≤ μ (n+k) := by
  apply upper a
  rw [← Nat.add_assoc]
  exact (pays a.toPrices n).imp (fun f => raise f (a.pos n) k) (fun f => f.iter (a.pos n) k)

theorem strictMono (a : Boundary o μ) : StrictMono μ := by
  apply strictMono_nat_of_lt_succ
  intro n
  have r := gap a n 1
  rw [Nat.cast_one,opow_one] at r
  exact (show μ n < μ n * omega0 by simpa using
    (isNormal_mul_right (a.pos n)).strictMono one_lt_omega0).trans_le r

theorem fast (a : Boundary o μ) (h : Force (J (15+n)) (μ n)) (k : ℕ) :
    μ n * credit k ≤ μ (n+(k+1)) := by
  apply upper a
  rw [← Nat.add_assoc]
  exact .inl (R5KFairOverflow.Deep.scale h (a.pos n) k)

theorem old_tail (a : Boundary o μ) (h : ¬NewBelow o (peak μ)) :
    ∃ N, ∀ n ≥ N, ¬Force (J (15+n)) (μ n) ∧ Gain o (15+n) (μ n) ∧
      ∀ Q i, Charged o (15+n) Q i ↔ μ n ≤ rank Q i := by
  unfold NewBelow at h
  push Not at h
  obtain ⟨P,i,k,p⟩ := h
  obtain ⟨N,l⟩ := Ordinal.lt_iSup_iff.mp k
  refine ⟨N,fun n b => ?_⟩
  have no : ¬Force (J (15+n)) (μ n) := fun f =>
    (l.trans_le ((strictMono a).monotone b)).not_ge (R5KFairCheckpoint.floor f (p _))
  have g := (pays a.toPrices n).resolve_left no
  exact ⟨no,g,fun Q j => ⟨fun t => g.floor t,fun e => ((a.law n Q j).mpr e).2⟩⟩

theorem high (a : Boundary o μ) : cap ≤ peak μ := by
  obtain ⟨P,_,_,tests⟩ := R5KFairOverflow.Deep.tests
  by_contra! l
  obtain ⟨_,i,e,t⟩ := tests (peak μ) l
  exact t o (((a.toPrices.both P i).mpr e.ge _).1)

theorem cap_shape (a : Boundary o μ) (h : NewBelow o (peak μ)) :
    ∃ ξ : O, 0 < ξ ∧ peak μ = omega0 ^ (cap * ξ) := by
  have e : omega0 ^ cap = cap := R5KFairOverflow.Deep.fix 3
  apply a.toPrices.factor (b:=cap) (R5KFairOverflow.Deep.pos 4) (e.trans_le (high a))
  rw [e]
  intro x l
  obtain ⟨P,j,_,t⟩ := R5KFairCheckpoint.sourceAt (l.trans a.low)
  obtain ⟨n,k⟩ := h P j (t.trans_lt l)
  have f : Force (J (max n 15)) (Order.succ x) := by
    apply Keys.gain (o:=o) _ (le_max_right ..)
    intro Q i c
    exact Order.succ_le_iff.mpr (lt_of_not_ge fun s =>
      k ((c.above (s.trans_eq t.symm)).lower (le_max_left ..)))
  by_contra! small
  have m := small.trans_le (mul_le_mul_left (Order.lt_succ x).le cap)
  obtain ⟨r,lt,fr⟩ := R5KFairOverflow.Deep.boost f (bot_le.trans_lt (Order.lt_succ _)) m
  obtain ⟨Q,i,_,eq⟩ := R5KFairCheckpoint.sourceAt a.low
  exact lt.not_ge ((R5KFairCheckpoint.floor fr (((a.toPrices.both Q i).mpr eq.ge _).1)).trans_eq eq)

theorem alternatives (a : Boundary o μ) :
    (NewBelow o (peak μ) ∧ ∃ ξ : O, 0 < ξ ∧ peak μ = omega0 ^ (cap * ξ)) ∨
    (cap * R5KFairCheckpoint.mass ≤ peak μ ∧
      ∃ N, ∀ n ≥ N, ¬Force (J (15+n)) (μ n) ∧ Gain o (15+n) (μ n) ∧
        ∀ Q i, Charged o (15+n) Q i ↔ μ n ≤ rank Q i) := by
  by_cases h : NewBelow o (peak μ)
  · exact .inl ⟨h,cap_shape a h⟩
  have lt : cap < peak μ := by
    apply (high a).lt_of_ne
    intro e
    apply h
    intro Q i l
    by_contra! g
    exact l.not_ge (e.ge.trans (R5KFairOverflow.Deep.high g))
  exact .inr ⟨a.toPrices.growth lt,old_tail a h⟩

#print axioms point
#print axioms strictMono
#print axioms alternatives
end R5KFairOneTest
