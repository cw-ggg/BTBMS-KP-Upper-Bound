import R5KLogicSemantics

namespace R5KLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Formula Function R4Logic
variable {U O : Type} [LinearOrder O] {V : Relation U} {w c : U}

/-- Only the initial names are needed for the two distinguished leaves.
In particular `c` need not be the first uncountable ordinal of a model. -/
structure Names (V : Relation U) (w c : U) (O : Type) [LinearOrder O] where
  num : ℕ → U
  dot : O → U
  numbers : Numerals V num
  omega : ∀ x, Mem V x w ↔ ∃ n, num n = x
  large : ∀ x, Mem V x c ↔ ∃ i, dot i = x
  segment : ∀ i x, Mem V x (dot i) ↔ ∃ j, j < i ∧ dot j = x
  point : O

namespace Names
variable (D : Names V w c O)
include D

theorem small_omega : NumberSet V w := by
  refine ⟨⟨D.num 0,(D.omega _).mpr ⟨_,rfl⟩,D.numbers.1⟩,?_,?_⟩
  · intro x m
    obtain ⟨i,rfl⟩ := (D.omega _).mp m
    exact ⟨D.num (i+1),(D.omega _).mpr ⟨_,rfl⟩,D.numbers.2 _⟩
  intro x m
  obtain ⟨i,rfl⟩ := (D.omega _).mp m
  cases i with
  | zero => exact .inl D.numbers.1
  | succ i => exact .inr ⟨D.num i,(D.omega _).mpr ⟨_,rfl⟩,D.numbers.2 _⟩

theorem good : NumberSet V w ∧ Head.Ord V c ∧ ¬Index.Zero V c := by
  refine ⟨D.small_omega,⟨?_,?_⟩,fun e => e (D.dot D.point) ((D.large _).mpr ⟨_,rfl⟩)⟩
  · intro x h y k
    obtain ⟨i,rfl⟩ := (D.large _).mp h
    obtain ⟨j,_,rfl⟩ := (D.segment _ _).mp k
    exact (D.large _).mpr ⟨j,rfl⟩
  intro x h y k z l
  obtain ⟨i,rfl⟩ := (D.large _).mp h
  obtain ⟨j,hj,rfl⟩ := (D.segment _ _).mp k
  obtain ⟨a,ha,rfl⟩ := (D.segment _ _).mp l
  exact (D.segment _ _).mpr ⟨a,ha.trans hj,rfl⟩

/-- The boundedness principle is used only on the graph test for the
specified `f`. On a putative surjection its rows are already total. -/
def RowBound (f : U) :=
  (∀ n, ∃ i, Graph.Entry V f (D.num n) (D.dot i)) →
  ∃ β, ∀ n, ∃ i, i < β ∧ Graph.Entry V f (D.num n) (D.dot i)

theorem no_surj {f : U} (ir : ∀ x, ¬Mem V x x) (bound : D.RowBound f) :
    ¬Graph.Surj V f w c := by
  rintro ⟨g,onto⟩
  have total (n : ℕ) : ∃ i, Graph.Entry V f (D.num n) (D.dot i) := by
    obtain ⟨y,h,_⟩ := g.2 _ ((D.omega _).mpr ⟨n,rfl⟩)
    obtain ⟨i,rfl⟩ := (D.large _).mp ((onto _).mpr ⟨_,h⟩)
    exact ⟨i,h⟩
  obtain ⟨β,low⟩ := bound total
  obtain ⟨x,h⟩ := (onto _).mp ((D.large _).mpr ⟨β,rfl⟩)
  obtain ⟨n,rfl⟩ := (D.omega _).mp (g.domain h)
  obtain ⟨i,lt,e⟩ := low n
  exact ir _ ((D.segment _ _).mpr ⟨i,lt,g.single e h⟩)

theorem leaves {α J : Type} [LinearOrder J] {b : U → J} {a d : α} (ρ : α → U)
    (hw : ρ a = w) (hc : ρ d = c) (birth : Birth V b) (bound : ∀ f, D.RowBound f) :
    N.Holds V ρ (tr (seed a d) true Small.good.form) ∧
      ∀ t, N.Holds V ρ (tr (update (seed a d) 2 t) false Small.surjection.form) := by
  rw [good_real,hw,hc]
  refine ⟨D.good,fun t => ?_⟩
  rw [test_real,hw,hc]
  exact D.no_surj (fun x h => lt_irrefl (b x) (birth h)) (bound _)
end Names
end R5KLogic
