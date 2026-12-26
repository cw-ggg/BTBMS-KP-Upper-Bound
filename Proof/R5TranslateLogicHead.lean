import R5TranslateLogicStandard
import R5TranslateSymbols

/-! 逐行附加逻辑检查，沿用 Symbols.P 的实际燃料。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5TranslateLogic
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperChecker R5UpperKB.Machine
open R5UpperTranslation Encodable R5TranslateVerified R5TranslateSymbols
open Raw (PR PRPred Func)
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
local notation "M" => RawModel.standardModel

def eqn (x y : α) := R.pair (num R 0) (R.pair x y)

def Logic (u : α) :=
  let p := R.left u
  let x := R.left (R.right u)
  let y := R.left (R.right (R.right u))
  let b := R.left (R.right (R.right (R.right u)))
  let c := R.right (R.right (R.right (R.right u)))
  Table R p ∨ p = eqn R x x ∨
    (Rename R false x y b c ∧ (p = imp R (eqn R x y) (imp R b c) ∨
      p = imp R c (ex R 5 x b) ∨ p = imp R (gen R 5 x b) c)) ∨
    (Rename R true x y b c ∧ (p = imp R c (ex R 6 x b) ∨ p = imp R (gen R 6 x b) c))

theorem pr_logic' : PRPred Logic := by
  have p := PR.id.left
  have x := PR.id.right.left
  have y := PR.id.right.right.left
  have b := PR.id.right.right.right.left
  have c := PR.id.right.right.right.right
  have eq := (pr_num 0).pair (x.pair y)
  have refl := p.eq ((pr_num 0).pair (x.pair x))
  have rep := p.eq (R5UpperTranslation.pr_imp eq (R5UpperTranslation.pr_imp b c))
  have forms (i) := (p.eq (R5UpperTranslation.pr_imp c (R5UpperTranslation.pr_ex i x b))).or
    (p.eq (R5UpperTranslation.pr_imp (R5UpperTranslation.pr_neg
      (R5UpperTranslation.pr_ex i x (R5UpperTranslation.pr_neg b))) c))
  exact (pr_table.pre p).or (refl.or (((pr_rename false x y b c).and (rep.or (forms 5))).or
    ((pr_rename true x y b c).and (forms 6))))

theorem logic_std (u : Line) : Logic M (encode u) ↔ logic u.2 u.1 := by
  rcases u with ⟨p,x,y,b,c⟩
  have eq (x y : ℕ) : eqn M x y = formulaCode (.eq x y) := rfl
  have exn (x : ℕ) (p : Formula) : ex M 5 x (formulaCode p) = formulaCode (.ex x p) := rfl
  have exs (x : ℕ) (p : Formula) : ex M 6 x (formulaCode p) = formulaCode (.exSet x p) := rfl
  have gn (x : ℕ) (p : Formula) : gen M 5 x (formulaCode p) = formulaCode (.all x p) := rfl
  have gs (x : ℕ) (p : Formula) : gen M 6 x (formulaCode p) = formulaCode (.allSet x p) := rfl
  simp only [Logic,proj₁,proj₂,encode_prod_val,encode_nat,tag,val,Nat.unpair_pair,
    show ∀ p : Formula, encode p = formulaCode p from fun _ => rfl,eq,exn,exs,gn,gs,imp_std,
    table_std,rename_std,Bool.false_eq_true,↓reduceIte,formulaCode_injective.eq_iff,logic]

def Tests (h : α) := ∀ i, i < R.S (top R h) →
  (Run R (leafTest pr_logic) (slot R h i) ↔ Logic R (slot R h i))

theorem pr_tests : PRPred Tests := by
  have a := pr_slot PR.id.left PR.id.right
  refine (((pr_run (leafTest pr_logic) a).iff (pr_logic'.pre a)).allBound countProg.pr.succ).of_iff ?_
  intro N l z W r i; simp only [Tests,top,r.left_pair,r.right_pair]

theorem tests_std (h : ℕ) : Tests M h := by
  intro i _
  rw [slot_std,run_std,logic_std]; simp

def checks : Extra checker := ⟨Tests,pr_tests,fun h _ => tests_std h⟩
def B := strengthen P checks

theorem standard_head (p e : ℕ) : standard (indexOf B.head.code) p e ↔ checker.verify p e := by
  rw [std_test]; change checker.verify (tag (Nat.pair p e)) (val (Nat.pair p e)) ↔ _
  simp only [tag,val,Nat.unpair_pair]

open R5UpperKB R5AdmissibleModel GapStudy.Separation OmegaY.PTO.Gap.Reduct
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} [LinearOrder (N L)]
    [_root_.Zero (N L)] (r : RawModel (E L)) {h : N L}

theorem accepted : Accepted L B h ↔ Accepted L P h ∧ Tests r h := accepted_more P checks L r h

theorem checked (ok : Accepted L B h) : Check r h ∧ Tests r h :=
  ((accepted r).mp ok).imp_left (fun e => (strict r e).1)

theorem line (ok : Accepted L B h) (i : N L) (hi : i < r.S (top r h)) :
    Row r h i (slot r h i) ∧ (Run r (leafTest pr_logic) (slot r h i) ↔ Logic r (slot r h i)) :=
  ⟨(checked r ok).1.step r hi,(checked r ok).2 i hi⟩

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem same_record (x y t : N L) : Record L B h x y t ↔ Record L P h x y t := Iff.rfl

theorem certificate (x y t : N L) : Cert r B h x y t ↔ Record L B h x y t := cert_iff r x y t

end
end R5TranslateLogic
