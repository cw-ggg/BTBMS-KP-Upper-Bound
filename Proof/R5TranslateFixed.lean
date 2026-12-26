import R5TranslateFixedKeep

/-! 普通 BTBMS 的条件严格上界。实现换燃料后重新生成头的记录图和每个原子图。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateFixed
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5AdmissibleSemantics
open R5TranslatePool (entries Diagram AtomRule)
open R5TranslateProgram (DiagramFor OpenLeaf I)
open R5TranslateVerified (Matrix Number T Linked)
open R5TranslateLeaves (Y Body)
open R5TranslateNumber (Laws Other MatrixRead)
open R5TranslateRows (ValidAt budget rank width)
open R5UpperChecker (checker proofs)
open R5UpperKB.Machine (implementation Parts)
noncomputable section
variable (C : Parts checker)

def Uniform := ∀ {X : Type} [Nonempty X] {W : Relation X} {M : Layer W}
  [LinearOrder (N M)] [_root_.Zero (N M)] (r : RawModel (E M)), Spec r C

def Residual := ∀ {X : Type} [Nonempty X] {W : Relation X} {M : Layer W}
    {F : R5UpperTruth.Frame M} {G : M.M} {J : F.Context G}
    [LinearOrder (N M)] [_root_.Zero (N M)] {r : RawModel (E M)}
    {h b d : N M} {a U S q : Obj W} {flag : Bool} {Q : DiagramFor J r (entries M a) h d},
    Placed J r C h b a flag d Q U S q → Remaining J r C h Q

theorem heads (a : Uniform C) (u : Residual C) : HeadSound (install C) := by
  intro X _ W M _ h ok
  obtain ⟨ord,z,⟨r⟩⟩ := model M
  obtain ⟨F⟩ := R5UpperTruth.frame M
  obtain ⟨G,eg,_,prep⟩ := actual r C (a r) F ok r.zero
  obtain ⟨J⟩ := F.context G
  obtain ⟨K,_,_,_,_,_,_,_,_,_,_,p⟩ := prep J
  rintro ⟨_,m,path⟩
  exact p.reject (u p) (K.trace_of_path m path (fun y x => (eg y x).mpr))

def Bound := HeadSound C ∧ R5AdmissibleRoot.Internal (implementation C) ∧
    ∀ p : R5AdmissibleDomain.PerSeed,
      R5AdmissibleDomain.B p.globalWO < Bare.pto Syntax.D₁Named ∧
      R5AdmissibleDomain.B p.globalWO < Bare.pto R5UpperEnumeration.UNamed

theorem upper (a : Uniform C) (u : Residual C) : Bound (install C) := by
  have e : HeadSound (install C) := heads C a u
  have t : R5AdmissibleRoot.Internal (implementation (install C)) := R5UpperKB.internal _ e
  refine ⟨e,t,fun p => ?_⟩
  have b := R5AdmissibleRoot.ordinary_strict (implementation (install C)) proofs t p
  exact ⟨b,b.trans_le R5UpperEnumeration.monotone⟩

theorem fixed_upper (u : Residual program) : Bound program := by
  have eq : install program = program := rfl
  rw [← eq]
  exact upper program (fun r => spec r) u

variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
    [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
    {A : AtomRule (inL V)}

/-- 适用于已具备一般求值定律的实现。 -/
structure Leaves (h : N L) (Q : Diagram R A) : Prop where
  matrix : ∀ i, i < R.S (top R h) → OpenLeaf R h i → Number R (slot R h i) →
    let u := slot R h i
    Matrix R (Y R u) (Body R u) → Linked R (T.eval R T.compSchema (R.right u)) (R.left u) →
    MatrixRead J Q (Y R u) (Body R u) ∨ ∃ (z : N L) (p : R5TranslateNumber.Form), Body R u=p.code.eval R z
  other : ∃e, ValidAt J e ∧ ∀ i, i < R.S (top R h) → OpenLeaf R h i → ¬Number R (slot R h i) →
    Other R (slot R h i) → ∀ (n : N L) σ f, budget R (R5TranslateRows.cap R h (width J R)) (rank R i 2) n →
    I J Q (stmt R h i) n.val σ f → PropAx (inL V) n.val f ∨ J.Leaf n.val f ∨ e n.val f

def Eval := ∀ {X : Type} [Nonempty X] {W : Relation X} {M : Layer W}
  [LinearOrder (N M)] [_root_.Zero (N M)] (r : RawModel (E M)),
  (∀ k, R5TranslateNumber.Agrees r C k) ∧ ∀ c d, Laws r C c d

def AfterEval := ∀ {X : Type} [Nonempty X] {W : Relation X} {M : Layer W}
    {F : R5UpperTruth.Frame M} {G : M.M} {J : F.Context G}
    [LinearOrder (N M)] [_root_.Zero (N M)] {r : RawModel (E M)}
    {h b d : N M} {a U S q : Obj W} {flag : Bool} {Q : DiagramFor J r (entries M a) h d},
    Placed J r C h b a flag d Q U S q → Leaves J r h Q

def General := ∀ {X : Type} [Nonempty X] {W : Relation X} {M : Layer W}
  [LinearOrder (N M)] [_root_.Zero (N M)] (r : RawModel (E M)), ∀ c d, Laws r C c d

theorem from_laws (s : Uniform C) (a : General C) (u : AfterEval C) : Bound (install C) := by
  refine upper C s ?_
  intro _ _ _ _ _ _ _ _ _ r _ _ _ _ _ _ _ _ _ p
  exact ⟨fun i l o n => ⟨fun _ _ _ _ _ _ => a r _ _,(u p).matrix i l o n⟩,(u p).other⟩

theorem from_eval (a : Eval C) (u : AfterEval C) : Bound (install C) :=
  from_laws C (fun r => of_all r C (a r).1) (fun r => (a r).2) u
end
end R5TranslateFixed
