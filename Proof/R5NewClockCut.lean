import R5NewClockSolve
import ZThree.DoubleChain

/-! 在一个工作域集合中同时截断所有时钟。最低点的反例本身是有界见证。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
noncomputable section
namespace R5NewClock.Cut
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D} {K : Space D}
    {X : Type} {τ : Input D X} {f g h j : X → Obj D} {t : Obj D}
    (A : Frame W) (B : Ground A.view)

def edge (E x y : Obj D) := ∃ z, mem z A.set ∧ paired A B x y z ∧ mem z E

theorem edge_plain (a : Mark W τ f) (b : Mark W τ g) (c : Mark W τ h) :
    Plain W τ (fun w => edge A B (f w) (g w) (h w)) := by
  refine Plain.existsPart false (Mark.const A.power.1) ?_
  intro Y υ π m z k
  exact (paired_plain A B (m.pull b) (m.pull c) k).and (Plain.mem k (m.pull a))

def misses (I E Z : Obj D) :=
  Sub Z A.set ∧ (∃ i, mem i I ∧ mem i Z) ∧
    ¬∃ i, mem i I ∧ mem i Z ∧ ∀ y, mem y I → edge A B E y i → ¬mem y Z

theorem misses_plain (a : Mark W τ f) (b : Mark W τ g) (c : Mark W τ h) :
    Plain W τ (fun w => misses A B (f w) (g w) (h w)) := by
  refine (Frame.sub_plain c (Mark.const A.power.1)).and (Plain.and ?_ ?_)
  · refine Plain.existsPart false a ?_
    intro Y υ π m i k
    exact Plain.mem k (m.pull c)
  refine Plain.neg (Plain.existsPart false a ?_)
  intro Y υ π m i k
  refine (Plain.mem k (m.pull c)).and (Plain.forallPart false (m.pull a) ?_)
  intro Z κ σ n y l
  exact (edge_plain A B ((m.trans n).pull b) l (n.pull k)).imp
    (Plain.mem l ((m.trans n).pull c)).neg

def Detect (t : Obj D) := ∀ I E, mem I t → mem E t →
  (∃ Z, W.has Z ∧ misses A B I E Z) → ∃ Z, mem Z t ∧ misses A B I E Z

theorem detect (w : Prepared W 1 K) : Require W K 1 (Detect A B) := by
  let P := fun p : Obj D × Obj D => misses A B p.1 p.2
  have a := (Packs.one D).up.existential (P:=P) w
    ((misses_plain A B (Mark.id W).fst.fst (Mark.snd W (OneArg D)).fst
      (Mark.snd W _)).grade _ _)
  exact a.weaken fun _ _ h _ _ i e => h _ ((WithinSet.one i).bind e)

/-- 只对截断的族量词检查最小元，域与关系均已在截断内。 -/
def Clock (t : Obj D) (I E : A.view.F) :=
  A.region t I ∧ A.region t E ∧
  (∀ i, A.view.upper i I → ¬ B.edge E i i) ∧
  (∀ i j k, A.view.upper i I → A.view.upper j I → A.view.upper k I →
    B.edge E i j → B.edge E j k → B.edge E i k) ∧
  (∀ i j, A.view.upper i I → A.view.upper j I → B.edge E i j ∨ i=j ∨ B.edge E j i) ∧
  ∀ Z, A.region t Z → (∃ i, A.view.upper i I ∧ A.view.upper i Z) →
    ∃ i, A.view.upper i I ∧ A.view.upper i Z ∧
      ∀ j, A.view.upper j I → B.edge E j i → ¬A.view.upper j Z

theorem reflect_clock (u : W.has t) (q : Detect A B t) {I E : A.view.F} :
    Clock A B t I E ↔ A.region t I ∧ A.region t E ∧ RealClock.Clock B I E := by
  refine ⟨?_,fun ⟨i,e,a,b,c,k⟩ => ⟨i,e,a,b,c,fun Z _ => k Z⟩⟩
  rintro ⟨i,e,a,b,c,k⟩
  refine ⟨i,e,a,b,c,?_⟩
  rintro Z ⟨x,m,n⟩
  by_contra no
  have d : misses A B I.val E.val Z.val := by
    refine ⟨Z.property.2,⟨x.val,m,n⟩,?_⟩
    rintro ⟨y,l,p,r⟩
    let Y : A.view.R := ⟨y,I.property.2 _ l⟩
    exact no ⟨Y,l,p,fun j v h => r _ v ((relation_iff A B E j Y).mpr h)⟩
  obtain ⟨z,f,g,⟨y,l,p⟩,r⟩ := q _ _ i e ⟨_,Z.property.1,d⟩
  obtain ⟨v,j,h,o⟩ := k ⟨z,Scope.down u f,g⟩ f ⟨⟨y,I.property.2 _ l⟩,l,p⟩
  refine r ⟨v.val,j,h,?_⟩
  intro y m s
  let Y : A.view.R := ⟨y,I.property.2 _ m⟩
  exact o Y m ((relation_iff A B E Y v).mp s)

end R5NewClock.Cut
