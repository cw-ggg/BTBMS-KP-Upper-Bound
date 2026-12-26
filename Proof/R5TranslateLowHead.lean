import R5TranslateLowForms
import R5TranslateSymbols
import R5TranslateVerifiedJoin
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5TranslateLow
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperChecker R5UpperKB.Machine
open R5UpperTranslation R5TranslateVerified Encodable Denumerable
open Raw (PR PRPred Func)
open GapStudy GapStudy.ThreeSort
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
local notation "M" => RawModel.standardModel
variable {a b c d f g : Func}
open R5TranslateRec (matrixCode matrix_std)
open R5TranslateSymbols (P)
open R5AdmissibleDomain (realOrder)
open R5UpperKB

def Fixed (p : α) := ∃ q, (shape q ∨ q = Tagged.statement realOrder) ∧ p = num R (formulaCode q)

theorem pr_fixed : PRPred Fixed := by
  have test (q : Formula) := PR.id.eq (pr_num (formulaCode q))
  have gate (i) := test (.ex 0 (Tagged.tag i 0))
  have ext := (test (Tagged.extAx 0)).or (test (Tagged.extAx 1))
  refine (((gate 0).or ((gate 1).or ((gate 2).or ext))).or (test (Tagged.statement realOrder))).of_iff ?_
  intro N l z W r j
  simp only [Fixed,shape,or_and_right,exists_or,exists_eq_left]

def Modes (u : α) :=
  let p := R.left u
  let b := matrixCode R u
  Fixed R p ∨ CA R .num b p ∨ CA R .real b p ∨ Clock R b p

def Tests (h : α) := ∀ i, i < R.S (top R h) →
  (Run R (leafTest pr_sorts) (slot R h i) ↔ Modes R (slot R h i))

theorem pr_tests : PRPred Tests := by
  have w := pr_slot PR.id.left PR.id.right
  have p := w.left
  have b := w.right.right.right.left
  have v := (pr_fixed.pre p).or ((pr_CA .num b p).or ((pr_CA .real b p).or (pr_clock' b p)))
  refine (((pr_run (leafTest pr_sorts) w).iff v).allBound countProg.pr.succ).of_iff ?_
  intro N l z W r j
  simp only [Tests,Modes,matrixCode,top,r.left_pair,r.right_pair]

theorem modes_std (p : Formula) (a : Aux) : Modes M (encode (p,a)) ↔ sorts a p := by
  have l : (M).left (encode (p,a)) = formulaCode p := by
    rw [proj₁,encode_prod_val,tag,Nat.unpair_pair]; rfl
  have k : Fixed M (formulaCode p) ↔ shape p ∨ p = Tagged.statement realOrder := by
    simp only [Fixed,num_std,formulaCode_injective.eq_iff]
    exact ⟨by rintro ⟨_,h,rfl⟩; exact h,fun h => ⟨_,h,rfl⟩⟩
  rw [Modes,matrix_std,l]
  simp only [k,ca_std,clock_std,sorts]
  have spin (A B C D E : Prop) : (A ∨ E) ∨ B ∨ C ∨ D ↔ A ∨ B ∨ C ∨ D ∨ E := by tauto
  exact spin _ _ _ _ _

theorem tests_std (h : ℕ) : Tests M h := by
  intro i _
  rw [slot_std,run_std]
  generalize (allRows h).getD i blank = z
  rcases z with ⟨p,a⟩
  rw [modes_std]
  simp

def extra : Extra checker := ⟨Tests,pr_tests,fun h _ => tests_std h⟩
def B := strengthen P extra

theorem standard_head (p e : ℕ) : standard (indexOf B.head.code) p e ↔ checker.verify p e := by
  rw [std_test,R5AdmissibleRoot.accepts,Nat.unpair_pair]

theorem passes (h : α) : Pass R B h ↔ R5TranslateEnd.Strict R h ∧ Tests R h :=
  (pass_more R P extra h).trans (and_congr_left' (R5TranslateEnd.pass_checked R h))

open GapStudy.Separation OmegaY.PTO.Gap.Reduct R5AdmissibleModel
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] (r : RawModel (E L))

theorem checked_head (h : N L) : Accepted L B h ↔ Accepted L P h ∧ Tests r h :=
  accepted_more P extra L r h

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem records (h x y t : N L) : Record L B h x y t ↔ Record L P h x y t := Iff.rfl

theorem line {h i : N L} (ok : Accepted L B h) (pos : i < r.S (top r h)) :
    Row r h i (slot r h i) ∧ (Run r (leafTest pr_sorts) (slot r h i) ↔ Modes r (slot r h i)) := by
  obtain ⟨v,t⟩ := (checked_head r h).mp ok
  exact ⟨(R5TranslateSymbols.strict r v).1.step r pos,t _ pos⟩

theorem clock_branch {h i : N L} (ok : Accepted L B h) (pos : i < r.S (top r h))
    (c : Clock r (matrixCode r (slot r h i)) (stmt r h i)) : R5TranslateRec.Branch r (slot r h i) :=
  ⟨((line r ok pos).2).mpr (.inr (.inr (.inr c))),c.2.2.2.2⟩
end
end R5TranslateLow
