import R5TranslateProgramUnified
import R5TranslateLogicRows
import R5TranslateNumber
import R5TranslateSorts
import R5TranslateLowHead
import R5TranslateAtoms
import R5TranslateLogic
import R5TranslateLowGuard

/-! 单一原 checker 的合取头。两个 sorts 检验共用整行判据，不能按析取次序配对。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateCombined
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateVerified
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open R5AdmissibleModel
open R5TranslateSymbols (P fuel)
open R5UpperChecker (checker pr_number pr_logic pr_sorts)
open R5TranslateSorts (Six)
open R5TranslateLow (CA Clock)
open R5TranslateRec (matrixCode)
noncomputable section

def program : Machine.Parts checker :=
  meet R5TranslateLogic.program (meet R5TranslateSorts.B R5TranslateLow.B)

theorem standard_head (p e : ℕ) : standard (indexOf program.head.code) p e ↔ checker.verify p e := by
  rw [Machine.std_test,R5AdmissibleRoot.accepts,Nat.unpair_pair]

theorem standard_pass (h : ℕ) : Machine.Pass RawModel.standardModel program h ↔
    checker.verify (R5UpperChecker.tag h) (R5UpperChecker.val h) := pass_standard program h

variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L)) {h i : N L}

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem joint (h : N L) : Accepted L program h ↔ Accepted L R5TranslateLogic.program h ∧
    Accepted L R5TranslateSorts.B h ∧ Accepted L R5TranslateLow.B h :=
  (accepted_meet _ _ L h).trans (and_congr_right' (accepted_meet _ _ L h))

theorem checks (h : N L) : Accepted L program h ↔ R5TranslateEnd.Strict R h ∧
    R5TranslateExpand.Selected R h ∧ Tests R h ∧ R5TranslateLogic.Tests R h ∧
    R5TranslateSorts.Tests R h ∧ R5TranslateLow.Tests R h := by
  rw [joint,R5TranslateLogic.joint R,R5TranslateLogic.accepted R,R5TranslateSorts.passes R,
    R5TranslateLow.checked_head R,R5TranslateProgram.checks R,show Accepted L P h ↔ _ from R5TranslateEnd.accepted R]
  tauto

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem records (h x y t : N L) : (Record L program h x y t ↔ Record L P h x y t) ∧
    (Record L program h x y t ↔ Record L R5TranslateProgram.program h x y t) ∧
    (Record L program h x y t ↔ Record L R5TranslateLogic.B h x y t) ∧
    (Record L program h x y t ↔ Record L R5TranslateSorts.B h x y t) ∧
    (Record L program h x y t ↔ Record L R5TranslateLow.B h x y t) :=
  ⟨Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl⟩

theorem fixed : R5TruthArithmetic.fuel program = fuel ∧ R5TranslateImp.Correct R fuel ∧
    E L (indexOf (Machine.implementation program).index) = Machine.Cmp R program ∧
    ∀ h x y t, Machine.Cert R program h x y t ↔ Record L program h x y t :=
  ⟨rfl,R5TranslateSymbols.correct_P R,Machine.same program R,fun _ _ _ _ =>
    R5TranslateSymbols.cert_iff R _ _ _⟩

variable {R}

theorem branches (R : RawModel (E L)) (ok : Accepted L program h) :
    Accepted L R5TranslateProgram.program h ∧ Accepted L R5TranslateLogic.B h ∧
    Accepted L R5TranslateVerified.B h ∧ Accepted L R5TranslateSorts.B h ∧ Accepted L R5TranslateLow.B h := by
  obtain ⟨p,l⟩ := (R5TranslateLogic.joint R h).mp ((joint h).mp ok).1
  obtain ⟨s,_,n⟩ := (R5TranslateProgram.checks R h).mp p
  exact ⟨p,l,(accepted_B L R h).mpr ⟨s.1,n⟩,((joint h).mp ok).2⟩

def Low (R : RawModel (E L)) (u : N L) :=
  CA R .num (matrixCode R u) (R.left u) ∨ CA R .real (matrixCode R u) (R.left u) ∨
    Clock R (matrixCode R u) (R.left u)

structure Line (R : RawModel (E L)) (h i u : N L) : Prop where
  row : Row R h i u
  number : Run R (leafTest pr_number) u ↔ Number R u
  logic : Run R (leafTest pr_logic) u ↔ R5TranslateLogic.Logic R u
  sorts : Run R (leafTest pr_sorts) u ↔ Six R (R.left u) ∨ R5TranslateSorts.Other R u
  low : Run R (leafTest pr_sorts) u ↔ Six R (R.left u) ∨ Low R u

theorem line (ok : Accepted L program h) (m : i<R.S (top R h)) : Line R h i (slot R h i) := by
  obtain ⟨s,_,a,b,c,d⟩ := (checks R h).mp ok
  exact ⟨s.1.step R m,a i m,b i m,c i m,d i m⟩

theorem split (ok : Accepted L program h) (m : i<R.S (top R h)) :
    let u := slot R h i
    Leaf R u ↔ R5TranslateLogic.Logic R u ∨ Six R (R.left u) ∨ Number R u ∨
      (R5TranslateSorts.Other R u ∧ Low R u) := by
  have a := line ok m
  dsimp only [Leaf]
  rw [a.number,a.logic,a.low]
  have e := a.low.symm.trans a.sorts
  tauto

theorem decode (R : RawModel (E L)) (ok : Accepted L program h) :
    ∃ a b c, GraphOf L (slot R h) a ∧ GraphOf L (cells R h) b ∧ GraphOf L (stmt R h) c ∧
      ∀ i u : N L, Mem (inL V) i.val (R.S (top R h)).val → Graph.Entry (inL V) a i.val u.val →
        Line R h i u ∧ Graph.Entry (inL V) c i.val (R.left u).val := by
  obtain ⟨a,b,c,s,t,v⟩ := graphs L R h
  refine ⟨a,b,c,s,t,v,?_⟩
  intro i u m e
  rw [(s i u).mp e]
  exact ⟨line ok ((order L R _ _).mpr m),(v _ _).mpr rfl⟩
end
end R5TranslateCombined
