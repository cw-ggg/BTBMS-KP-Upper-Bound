import R5TranslateVerifiedJoin
import R5TranslateLeavesRange
import R5TranslateSortsRead

/-! 不改通过头的燃料。只核对原 sorts 判定与九个分支的双向等价。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5TranslateSorts
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy GapStudy.ThreeSort
open R5UpperKB R5UpperKB.Machine R5UpperChecker R5UpperTranslation R5TranslateVerified
open R5AdmissibleDomain (realOrder)
open R5TranslateSymbols (P)
open Raw (PR PRPred)
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
local notation "M" => RawModel.standardModel

def Fixed (p : Formula) := shape p ∨ p = Tagged.statement realOrder

def Six (p : α) := ∃ q, Fixed q ∧ p = num R (formulaCode q)

theorem pr_six : PRPred Six := by
  have z (q : Formula) := PR.id.eq (pr_num (formulaCode q))
  have n (i : ℕ) := z (.ex 0 (Tagged.tag i 0))
  have s := (n 0).or ((n 1).or ((n 2).or ((z (Tagged.extAx 0)).or (z (Tagged.extAx 1)))))
  refine (s.or (z (Tagged.statement realOrder))).of_iff ?_
  intro X _ _ V r p
  simp only [Six,Fixed,shape,or_and_right,exists_or,exists_eq_left]

def caProg (k : Kind) : Prog (fun n => formulaCode (Tagged.ca k (.low (low (read n))))) :=
  build (pr_code.comp ((pr_ca k).comp pr_read))

def clockProg : Prog (fun n => formulaCode (Tagged.statement (RealClock.Syntax.axiomFor (low (read n))))) :=
  build (pr_code.comp (pr_clock_statement.comp pr_read))

def matrixCode (u : α) := R.left (R.right (R.right (R.right u)))

def Other (u : α) :=
  R.left u = (caProg .num).val R (matrixCode R u) ∨
  R.left u = (caProg .real).val R (matrixCode R u) ∨
  R.left u = clockProg.val R (matrixCode R u)

def Validate (u : α) := Run R (leafTest pr_sorts) u ↔ Six R (R.left u) ∨ Other R u

def Tests (h : α) := ∀ i, i < R.S (top R h) → Validate R (slot R h i)

theorem pr_tests : PRPred Tests := by
  have a := pr_slot PR.id.left PR.id.right
  have b := a.right.right.right.left
  have u (k) := a.left.eq ((caProg k).pr.comp b)
  have x := (u .num).or ((u .real).or (a.left.eq (clockProg.pr.comp b)))
  have t := (pr_run (leafTest pr_sorts) a).iff ((pr_six.pre a.left).or x)
  refine (t.allBound countProg.pr.succ).of_iff ?_
  intro N _ _ V r i
  simp only [Tests,Validate,Other,matrixCode,top,r.left_pair,r.right_pair]

theorem six_std (p : Formula) : Six M (formulaCode p) ↔ Fixed p := by
  simp only [Six,num_std,formulaCode_injective.eq_iff]
  exact ⟨by rintro ⟨_,a,rfl⟩; exact a,fun h => ⟨p,h,rfl⟩⟩

theorem validate_std (z : Line) : Validate M (Encodable.encode z) := by
  rcases z with ⟨p,x,y,b,c⟩
  have l {A B : Type} [Encodable A] [Encodable B] (a : A) (u : B) :
      (M).left (Encodable.encode (a,u)) = Encodable.encode a := by
    rw [proj₁,Encodable.encode_prod_val,tag,Nat.unpair_pair]
  have r {A B : Type} [Encodable A] [Encodable B] (a : A) (u : B) :
      (M).right (Encodable.encode (a,u)) = Encodable.encode u := by
    rw [proj₂,Encodable.encode_prod_val,val,Nat.unpair_pair]
  rw [Validate,run_std]
  simp only [Other,matrixCode,l,r,show ∀ q : Formula, Encodable.encode q = formulaCode q from fun _ => rfl,
    six_std,Fixed,Prog.std,read_code,formulaCode_injective.eq_iff]
  simp only [Encodable.encodek,Option.getD_some,sorts]
  tauto

theorem tests_std (h : ℕ) : Tests M h := by
  intro i _
  rw [slot_std]
  exact validate_std _

def extra : Extra checker := ⟨Tests,pr_tests,fun h _ => tests_std h⟩
def B := strengthen P extra

theorem standard_head (p e : ℕ) : standard (indexOf B.head.code) p e ↔ checker.verify p e := by
  rw [std_test,R5AdmissibleRoot.accepts,Nat.unpair_pair]

theorem pass_head (h : α) : Pass R B h ↔ R5TranslateEnd.Strict R h ∧ Tests R h :=
  (pass_more R P extra h).trans (and_congr_left' (R5TranslateEnd.pass_checked R h))

open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open R5AdmissibleModel
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} [LinearOrder (N L)]
    [_root_.Zero (N L)] (r : RawModel (E L))

theorem original_code (p : Formula) : code r p = num r (formulaCode p) := by
  have hp := R5TranslateLeaves.layer_pair r
  induction p <;> simp only [code,R5TranslateEnd.encode,formulaCode,neg,ex,
    R5TranslateLeaves.num_pair r hp] at * <;> simp only [*,R5TranslateLeaves.num_pair r hp]

theorem passes (h : N L) : Accepted L B h ↔ Accepted L P h ∧ Tests r h :=
  accepted_more P extra L r h

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem same_record (h x y t : N L) : Record L B h x y t ↔ Record L P h x y t := Iff.rfl

theorem joint (C : Parts checker) (h : N L) :
    Accepted L (meet B C) h ↔ (Accepted L P h ∧ Tests r h) ∧ Accepted L C h :=
  (accepted_meet B C L h).trans (and_congr_left' (passes r h))

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem joint_record (C : Parts checker) (h x y t : N L) :
    Record L (meet B C) h x y t ↔ Record L P h x y t := Iff.rfl
end
end R5TranslateSorts
