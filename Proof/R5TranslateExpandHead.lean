import R5TranslateVerifiedJoin
import R5TranslateEndImage

/-! 在同一检验器上检查两个分配式的内部码。量化只及原来的行号。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5TranslateExpand
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperChecker R5UpperTranslation
open R5UpperKB R5TranslateVerified Encodable
open Raw (PR PRPred)
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
local notation "M" => RawModel.standardModel

/-- 只检查分配式。它的前件就是阶段零的全称化式。 -/
def audit (t : ℕ) (u : α) :=
  let x := R.left (R.right u)
  let w := R.right (R.right (R.right u))
  Syntax R x (imp R (gen R t x (imp R (R.left w) (R.right w))) (R.left u))

def Audit (h : α) := ∀ i, i < R.S (top R h) → audit R 5 (slot R h i) ∧ audit R 6 (slot R h i)

theorem pr_audit : PRPred Audit := by
  have u := pr_slot PR.id.left PR.id.right
  have x := u.right.left
  have w := u.right.right.right
  have q := pr_imp w.left w.right
  have s (t : ℕ) := pr_syntax x (pr_imp (pr_neg (pr_ex t x (pr_neg q))) u.left)
  refine (((s 5).and (s 6)).allBound countProg.pr.succ).of_iff ?_
  intro N l z T r h
  simp only [Audit,audit,top,gen,r.left_pair,r.right_pair]

theorem standard_five (b : Formula) (x : ℕ) :
    gen M 5 x (formulaCode b) = formulaCode (Formula.all x b) := rfl

theorem standard_six (b : Formula) (x : ℕ) :
    gen M 6 x (formulaCode b) = formulaCode (Formula.allSet x b) := rfl

theorem audit_std (h : ℕ) : Audit M h := by
  intro i _
  rw [slot_std]
  generalize (allRows h).getD i blank = u
  rcases u with ⟨p,x,y,b,c⟩
  have idf (r : Formula) : encode r = formulaCode r := rfl
  simp only [audit,proj₁,proj₂,encode_prod_val,encode_nat,idf,tag,val,Nat.unpair_pair,imp_std,standard_five,standard_six]
  exact ⟨syntax_std x ((Formula.all x (b.imp c)).imp p),
    syntax_std x ((Formula.allSet x (b.imp c)).imp p)⟩

def extra : Extra checker := ⟨Audit,pr_audit,fun h _ => audit_std h⟩

/-- 旧头的精确附加要求只涉及真正使用的消去位置。 -/
def Needed (h : α) := ∀ i q g, i < R.S (top R h) → Elim R h i q g →
  ∃ x, Syntax R x (imp R g (stmt R h i))

variable {h : α}

theorem needed (v : Audit R h) : Needed R h := by
  rintro i _ _ m ⟨_,rfl,⟨_,rfl,_⟩|⟨_,rfl,_⟩⟩
  · exact ⟨_,(v i m).1⟩
  exact ⟨_,(v i m).2⟩

end
open GapStudy.Separation OmegaY.PTO.Gap.Reduct R5AdmissibleModel
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} [LinearOrder (N L)]
    [_root_.Zero (N L)] (R : RawModel (E L)) {h i p : N L} {a : ℕ}

theorem premise {x b : N L} (s : Syntax R x (imp R b p)) : Syntax R x b := by
  have t := s.child R (R5TranslateEnd.neg_child R s)
  exact t.child R (R5TranslateEnd.and_child R t).1

theorem occurs_syntax (ok : Check R h) (v : Needed R h) (o : Occurs R h i a p) :
    ∃ x, Syntax R x p := by
  rcases o with ⟨m,⟨_,rfl⟩|⟨q,g,e,⟨_,rfl⟩|⟨_,rfl⟩⟩⟩
  · exact ⟨_,(ok.step R m).1⟩
  · obtain ⟨x,w⟩ := v i q _ m e
    exact ⟨x,premise R w⟩
  exact v i q _ m e

end
end R5TranslateExpand
