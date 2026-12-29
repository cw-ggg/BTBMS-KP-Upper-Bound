import R5KLowerGapNames
import R5KLowerGapGraph
import R5KLogicRoot

/-! A finite source and a necessary consequence for any local positive
record interpreter. No external truth of the unbounded conclusion is used. -/
set_option autoImplicit false
namespace R5KLowerGap.Record
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic R5KUpper
variable {U J H : Type} [LinearOrder J] [LinearOrder H]
  {V : Relation U} {b : U → J} {C : Scale J H} {R : Records U J H}
  {h : H} {s : J} {Q : Declared.Order}

theorem need (birth : Birth V b) (layers : Layers V b C R) (rules : Reads V b C R)
    (p : R h s (target V Q)) (a : Acc (· < ·) (C.key h s)) :
    ∃ z f, b z < C.key h s ∧ R4Logic.root V Q z ∧ Mem V f z ∧ b f < b z ∧
      (∀ e, Index.Zero V e → ¬ Mem V e f) ∧ Set.Infinite {x | Mem V x f} := by
  obtain ⟨z,l,t⟩ := root_of_record birth layers rules p a
  obtain ⟨f,m,k,g⟩ := Names.graph t
  exact ⟨z,f,l,t,m,birth m,k,g⟩

theorem impossible (birth : Birth V b) (layers : Layers V b C R) (rules : Reads V b C R)
    (a : Acc (· < ·) (C.key h s)) (e : U) (nil : Index.Zero V e)
    (fin : ∀ f, b f < C.key h s → ¬Mem V e f → Set.Finite {x | Mem V x f}) :
    ¬R h s (target V Q) := by
  intro p
  obtain ⟨_,f,l,_,_,m,k,g⟩ := need birth layers rules p a
  exact g (fin f (m.trans l) (k _ nil))

def FromTrees (A : Declared.Order → Prop) :=
  ∀ (Q : Declared.Order) (F : Set Formula) (d : R5KLogic.Tree F false true [R5KLogic.goal Q]) (m : ℕ),
  F.Finite → F ⊆ Source.theory → 2 ≤ m → d.height + 1 < m → d.cuts < m → A Q

theorem compile {A : Declared.Order → Prop} (k : FromTrees A) : Compile A := by
  intro Q F fin sub pr
  obtain ⟨_,_,_,f,s,t,l,c⟩ := R5KLogic.finite_budget (R5KLogic.compile Q F fin sub pr)
  exact k Q _ _ _ f s t l c

#print axioms need
#print axioms impossible
#print axioms compile
end R5KLowerGap.Record
