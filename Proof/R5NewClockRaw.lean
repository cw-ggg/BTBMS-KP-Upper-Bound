import R5NewClockAtoms

/-! 同一真实通过头上，从表构造到原末句的接线。未引入真算术。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation
open R5UpperKB.Machine
open R5TranslateCombined.Eval (checked)
open Pool
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} (A : Frame W)
    {B F : Bool → Obj D} {V : Obj D → Obj D → Obj D → Prop} {L : Obj D → Obj D → Prop}
    {h : M.N} {g : Obj D}

/-- 供原码增大引理代入的唯一字段。不涉及反射或推导。 -/
def TaggedRead := ∀ {a g : Obj D} {X : Type} {x : X} {U : Update D}
    {atom : X → Obj D → Obj D → Prop}, Truth.Sheet a (node R A a atom U) x g →
      Equations R a g (atom x) U

theorem actual (s : Schemas W 1) (t : TaggedRead R A) (P : Pool W B F)
    (v : LocalRow W V) (l : LocalRelation W L) :
    ∃ g, W.has g ∧ Equations R (domain F) g (atoms R A B F V L) (change B F) ∧
      Reads R (domain F) g (updates (change B F)) := by
  let atom := fun _ : Obj D => atoms R A B F V L
  have d : Atomic W (OneArg D) atom := fun _ _ _ _ _ _ i j => atoms_plain R A P v l i j
  have b := Active.one P.nums.zero
  have e := Truth.equations P.nums P.has (node_rule R A P.has d P.change_plain) b
  obtain ⟨g,w,q⟩ := e.solve s
  have r := t q
  exact ⟨g,w,r,reads A P.has w P.change_plain r P.slots (atom_agree R A)⟩

/-- 在实际的每一行上使用认证后的四类叶。 -/
structure Cases (h : M.N) (a g : Obj D) : Prop where
  logic : ∀ i, i < R.S (top R h) → R5TranslateLogic.Logic R (slot R h i) → Valid D a g (stmt R h i)
  fixed : ∀ i, i < R.S (top R h) → R5TranslateSorts.Six R (stmt R h i) → Valid D a g (stmt R h i)
  number : ∀ i, i < R.S (top R h) → R5TranslateVerified.Number R (slot R h i) →
    Valid D a g (stmt R h i)
  low : ∀ i, i < R.S (top R h) → R5TranslateSorts.Other R (slot R h i) →
    R5TranslateLow.Modes R (slot R h i) → Valid D a g (stmt R h i)

theorem Cases.leaves {a : Obj D} (e : Cases R h a g) : Leaves R h a g := by
  intro i m _ r
  rcases r with t|t|t|⟨t,v⟩
  · exact e.logic i m t
  · exact e.fixed i m t
  · exact e.number i m t
  exact e.low i m t v

theorem conclude (s : Schemas W 1) (t : TaggedRead R A) (P : Pool W B F)
    (v : LocalRow W V) (l : LocalRelation W L) (w : Pass R checked h)
    (c : ∀ g, W.has g → Equations R (domain F) g (atoms R A B F V L) (change B F) →
      Reads R (domain F) g (updates (change B F)) → Cases R h (domain F) g) :
    ∃ g, W.has g ∧ Equations R (domain F) g (atoms R A B F V L) (change B F) ∧
      Reads R (domain F) g (updates (change B F)) ∧
      Valid D (domain F) g (lastProg.val R (R.right h)) := by
  obtain ⟨g,a,b,d⟩ := actual R A s t P v l
  exact ⟨_,a,b,d,derive A P.has a d w ((c _ a b d).leaves R)⟩

end R5NewClock.Proof

namespace R5NewClock
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj GapStudy.ThreeSort.Arithmetic OneY.PairPTO.ACA
open R5TranslateCombined.Eval (checked)
open R5UpperChecker (proofs)
open R5AdmissibleDomain (standard_valid)

/-- 一级反例产生同一检查器内的分支、通过头和下降图。无真算术。 -/
theorem raw_failure {M : Model} (m : Numeric M) (l : LevelCA M 1) (n : ¬Good M) :
    ∃ (D : Basis M) (_ : OrderedBasis D) (W : Scope D) (K : Space D),
      Prepared W 1 K ∧ ∃ A : Frame W, ∃ (_ : LinearOrder M.N) (_ : Zero M.N)
        (R : RawModel M.pred) (f : M.N → M.N),
        Geo.Fn R.M f ∧ Graph (M:=A.view) f ∧ Through checked R f ∧
        R5UpperKB.Machine.Pass R checked (f R.zero) ∧ ∃ X, Reals A.view X ∧
          OmegaY.PTO.Gap.Descent.Path M.pred (fun x y => ∃ b,
            R5UpperKB.Machine.Cert R checked (f R.zero) x y b) X := by
  obtain ⟨a⟩ := Inner.lift_old m l
  obtain ⟨D,u,_,W,K,k⟩ := prepared_arithmetic a l
  obtain ⟨A⟩ := chooseFrame k
  have v : ¬Good A.view := fun i => n (induct_back checked A m k.schemas i (proofs.sound standard_valid))
  obtain ⟨r,z,U,f,p,q,e,b⟩ := failure checked A.numeric v
  exact ⟨D,u,W,K,k,A,r,z,U,f,p,q,e,b⟩

end R5NewClock
