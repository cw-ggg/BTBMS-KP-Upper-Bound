import R5NewStationHigh
import Refutation.Obstruction
import OneYTruth.ACA.UniformPR

/-! 取 §7 所需的可枚举数公理。数相等、数关系在高位恒定。 -/
set_option autoImplicit false
noncomputable section
namespace R5NewStation
open GapStudy GapStudy.Refutation GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second

def arith : ℕ → Low
  | 0 => firstZero
  | 1 => beforeSucc
  | n+2 => embed (paAt n) id id

theorem numerical (i : ℕ) : Numerical (arith i) := by
  match i with
  | 0 => exact zt
  | 1 => exact st
  | n+2 => exact embed_true _ (pa_correct _ (by rw [← paAt_range]; exact ⟨n,rfl⟩))

namespace Table
variable (D : Table)

def eval (a : ℕ → D.N) (p : Low) : Prop :=
  Low.rec (motive:=fun _ => (ℕ → D.N) → Prop)
    (fun i j b => b i = b j)
    (fun k i j b => D.rel k (b i) (b j))
    (fun _ _ _ => False) (fun _ _ _ => False)
    (fun _ e b => ¬ e b) (fun _ _ e t b => e b ∧ t b)
    (fun k _ e b => match k with
      | .num => ∀ x, e (cons b x)
      | .real => False) p a

structure Base (q : Primitive.Presented) : Prop extends D.Rules where
  zero : D.rel Raw.zeroIndex D.zero D.zero
  succ (i) : D.rel Raw.succIndex i (D.succ i)
  domain {w n} : D.m n (D.E w) → D.rel (indexOf q.domain_code) n n
  relation {i j} : D.χ i j → D.rel (indexOf q.relation_code) i j
  numbers (i) (a) : D.eval a (arith i)

variable {D} (h : D.Rules) {w : D.high.W}

theorem Rules.pure_iff (p : Low) (e : Pure p) (a : (D.view h).Args w) :
    (D.view h).low (D.view h).upper a p ↔ D.eval a.n p := by
  induction p generalizing w a with
  | eq | rel => exact Iff.rfl
  | mem | elem => exact e.elim
  | neg p ih =>
    constructor
    · intro b c
      exact (D.view h).low_refute b ((ih e a).mpr c)
    exact fun b _ f c => b ((ih e ((D.view h).move f a)).mp c)
  | and p q ip iq => exact and_congr (ip e.1 _) (iq e.2 _)
  | all k p ih =>
    cases k
    · constructor
      · intro b x
        exact (ih e _).mp (b (D.high.unit w) x)
      intro b v f x
      exact (ih e _).mpr (b x)
    exact e.elim

theorem Base.arithmetic {q : Primitive.Presented} (b : D.Base q) (i : ℕ)
    (a : (D.view b.toRules).Args w) :
    (D.view b.toRules).low (D.view b.toRules).upper a (arith i) :=
  (b.toRules.pure_iff _ (numerical i).1 a).mpr (b.numbers i _)
end Table
end R5NewStation
