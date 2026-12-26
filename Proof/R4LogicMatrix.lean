import R4LogicBounded

/-! A pure membership matrix for the arithmetic graph of each fixed program. -/
namespace R4Logic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Reduct Formula Function
open R3Logic
open Nat.Partrec (Code)

variable {U : Type} (V : Relation U)

def op (A x y z : U) := someIn V A fun p => Triple V p x y z

def table (w A : U) :=
  allIn V A (fun p => someIn V w fun i => someIn V w fun j =>
    someIn V w fun k => Triple V p i j k) ∧
  allIn V w (fun i => allIn V w fun j => someIn V w fun k =>
    op V A i j k ∧ allIn V w (fun u => op V A i j u → k = u))

def equations (w A B zero : U) := allIn V w fun i =>
  op V A i zero i ∧ op V B i zero zero ∧
  allIn V w (fun j => allIn V w fun s => Check.Succ V j s →
    allIn V w fun u => allIn V w fun v =>
      (op V A i j u → op V A i s v → Check.Succ V u v) ∧
      (op V B i j u → op V B i s v → op V A u i v))

def pairNum (w A B x y z : U) :=
  (Mem V x y ∧ someIn V w (fun t => op V B y y t ∧ op V A t x z)) ∨
  (¬Mem V x y ∧ someIn V w (fun t => someIn V w (fun u =>
    op V B x x t ∧ op V A t x u ∧ op V A u y z)))

def cell (w A B b h k v : U) :=
  someIn V w fun m => someIn V w fun t => someIn V w fun l =>
  someIn V w fun q => someIn V w fun d =>
  Check.Succ V k m ∧ op V B m h t ∧ Check.Succ V t l ∧
    Mem V v l ∧ op V B q l d ∧ op V A d v b

def run (w A B zero : U) : Code → U → U → Prop
  | .zero, _, y => y = zero
  | .succ, x, y => Check.Succ V x y
  | .left, x, y => someIn V w fun u => pairNum V w A B y u x
  | .right, x, y => someIn V w fun u => pairNum V w A B u y x
  | .pair c d, x, y => someIn V w fun u => someIn V w fun v =>
      run w A B zero c x u ∧ run w A B zero d x v ∧ pairNum V w A B u v y
  | .comp c d, x, y => someIn V w fun u =>
      run w A B zero d x u ∧ run w A B zero c u y
  | .prec c d, x, y => someIn V w fun a => someIn V w fun i =>
      someIn V w fun b => someIn V w fun h => pairNum V w A B a i x ∧
      (someIn V w fun u => cell V w A B b h zero u ∧ run w A B zero c a u) ∧
      (allIn V w fun k => Mem V k i → allIn V w fun u => cell V w A B b h k u →
        someIn V w fun v => someIn V w fun s => someIn V w fun t => someIn V w fun r =>
          Check.Succ V k s ∧ cell V w A B b h s v ∧ pairNum V w A B k u t ∧
          pairNum V w A B a t r ∧ run w A B zero d r v) ∧
      (allIn V w fun v => cell V w A B b h i v → v = y)
  | .rfind' c, x, y => someIn V w fun a => someIn V w fun m =>
      pairNum V w A B a m x ∧ ¬Mem V y m ∧
      (someIn V w fun t => pairNum V w A B a y t ∧ run w A B zero c t zero) ∧
      allIn V w fun k => ¬Mem V k m → Mem V k y → someIn V w fun v =>
        someIn V w fun t => pairNum V w A B a k t ∧ run w A B zero c t v ∧ ¬v = zero

def test (w A B zero : U) (e : ℕ) (i j : U) :=
  someIn V w fun t => someIn V w fun one => pairNum V w A B i j t ∧
    Check.Succ V zero one ∧ run V w A B zero (Denumerable.ofNat Code e) t one

def edge (Q : Declared.Order) (w A B zero : U) :=
  Descent.restrict (test V w A B zero) Q.dom Q.rel

def root (Q : Declared.Order) (z : U) :=
  someIn V z fun w => someIn V z fun A => someIn V z fun B => someIn V z fun f =>
  NumberSet V w ∧ table V w A ∧ table V w B ∧ Graph.OnDomain V f w ∧
  someIn V w fun zero => Index.Zero V zero ∧ equations V w A B zero ∧
    allIn V w (fun i => allIn V w fun j => edge V Q w A B zero i j → rises V f i j)

namespace Small
variable {n i j k l t u v : ℕ}

theorem operation (a : i < n) (b : j < n) (c : k < n) (d : l < n) :
    Small n (fun _ V σ => op V (σ i) (σ j) (σ k) (σ l)) := by
  unfold op
  repeat' first | apply triple <;> omega | bound_step

macro "arith_step" : tactic => `(tactic| first
  | apply Small.operation <;> omega | apply Small.succ <;> omega | bound_step)

theorem small_table (a : i < n) (b : j < n) :
    Small n (fun _ V σ => table V (σ i) (σ j)) := by
  unfold table
  repeat' first | apply triple <;> omega | arith_step

theorem small_equations (a : i < n) (b : j < n) (c : k < n) (d : l < n) :
    Small n (fun _ V σ => equations V (σ i) (σ j) (σ k) (σ l)) := by
  unfold equations
  repeat' arith_step

theorem small_pair (a : i < n) (b : j < n) (c : k < n) (d : l < n)
    (e : t < n) (f : u < n) :
    Small n (fun _ V σ => pairNum V (σ i) (σ j) (σ k) (σ l) (σ t) (σ u)) := by
  unfold pairNum
  repeat' arith_step

theorem small_cell (a : i < n) (b : j < n) (c : k < n) (d : l < n)
    (e : t < n) (f : u < n) (g : v < n) :
    Small n (fun _ V σ => cell V (σ i) (σ j) (σ k) (σ l) (σ t) (σ u) (σ v)) := by
  unfold cell
  repeat' arith_step

set_option maxHeartbeats 1000000 in
theorem small_run (p : Code) (a : i < n) (b : j < n) (c : k < n) (d : l < n)
    (e : t < n) (f : u < n) :
    Small n (fun _ V σ => run V (σ i) (σ j) (σ k) (σ l) p (σ t) (σ u)) := by
  induction p generalizing n t u <;> simp only [run]
  all_goals repeat' first
    | apply small_pair <;> omega | apply small_cell <;> omega | apply succ <;> omega
    | apply_assumption <;> omega
    | bound_step

theorem small_test (p : ℕ) (a : i < n) (b : j < n) (c : k < n) (d : l < n)
    (e : t < n) (f : u < n) :
    Small n (fun _ V σ => test V (σ i) (σ j) (σ k) (σ l) p (σ t) (σ u)) := by
  unfold test
  repeat' first
    | apply small_run <;> omega | apply small_pair <;> omega
    | apply succ <;> omega | bound_step

theorem small_edge (Q : Declared.Order) (a : i < n) (b : j < n) (c : k < n) (d : l < n)
    (e : t < n) (f : u < n) :
    Small n (fun _ V σ => edge V Q (σ i) (σ j) (σ k) (σ l) (σ t) (σ u)) := by
  have tt : Small n (fun _ _ _ => True) := (eq a a).equiv fun _ _ _ => by simp
  unfold edge Descent.restrict
  cases Q.dom <;> simp only [Descent.inside]
  all_goals repeat' first | exact tt | apply small_test <;> omega | bound_step

theorem small_root (Q : Declared.Order) : Small 1 (fun _ V σ => root V Q (σ 0)) := by
  unfold root
  repeat' first
    | apply numberSet <;> omega | apply small_table <;> omega | apply onDomain <;> omega
    | apply empty <;> omega | apply small_equations <;> omega | apply small_edge <;> omega
    | apply rises_small <;> omega | bound_step
end Small

#print axioms Small.small_root
end R4Logic
