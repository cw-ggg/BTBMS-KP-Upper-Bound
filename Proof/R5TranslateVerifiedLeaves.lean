import R5TranslateVerifiedLift
import R5TranslateVerifiedPlain
import R5TranslateVerifiedJoin
/-! 同一行上原算术测试与加强结构检验的双向校验。 -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5TranslateVerified
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperChecker R5UpperKB.Machine
open R5UpperTranslation Encodable Denumerable
open Raw (PR PRPred Func)
open Nat.Partrec (Code)
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
local notation "M" => RawModel.standardModel
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
variable {f g : Func}

def paProg : Prog (fun x => formulaCode (paAt x)) := build paAt_pr
def liftProg : Prog (fun p => formulaCode (liftFormula (read p))) :=
  build (pr_code.comp (pr_lift.comp pr_read))

def PA (x : α) :=
  let a := paProg.val R x
  (x = R.zero ∧ a = T.eval R (.fixed (liftF PA.axiomPair)) x) ∨
  ∃ n, n < x ∧ x = R.S n ∧ a = T.eval R T.sentence n ∧ Plain R (R.left n) ∧ Plain R (R.right n)

theorem pr_PA : PRPred PA := by
  have z := (PR.id.eq PR.zero).and (paProg.pr.eq (T.fixed (liftF PA.axiomPair)).pr)
  have i := PR.id.right
  have a := (paProg.pr.comp PR.id.left).eq (T.sentence.pr.comp i)
  have e := (PR.id.left.eq i.succ).and (a.and ((pr_plain.pre i.left).and (pr_plain.pre i.right)))
  refine (z.or (e.exBound PR.id)).of_iff ?_
  intro N l z W r j
  simp only [PA,r.left_pair,r.right_pair]

theorem pa_std (x : ℕ) : PA M x := by
  cases x with
  | zero => left; rw [Prog.std,T.fixed_std]; exact ⟨rfl,rfl⟩
  | succ n =>
    right; refine ⟨n,Nat.lt_succ_self _,rfl,?_,plain_std _,plain_std _⟩
    rw [Prog.std,T.sentence_std]; rfl

def ArStep (k : α) :=
  let t := R.left k
  let u := R.right k
  Ar R k ↔ t = num R 0 ∨ t = num R 1 ∨ t = num R 2 ∨
    (t = num R 3 ∧ Ar R u) ∨ (t = num R 4 ∧ Ar R (R.left u) ∧ Ar R (R.right u)) ∨
    (t = num R 5 ∧ Ar R (R.right u))

def Matrix (y b : α) := Ar R b ∧ ¬Free R true y b ∧ Syntax R y b ∧
  ∀ k, k < R.S b → IsCode R k → ArStep R k

theorem pr_arStep : PRPred ArStep := by
  have t (n) := PR.id.left.eq (pr_num n)
  have b := pr_run arithT PR.id.right.right
  have n := (t 3).and (pr_run arithT PR.id.right)
  have c := (t 4).and ((pr_run arithT PR.id.right.left).and b)
  exact (pr_run arithT PR.id).iff ((t 0).or ((t 1).or ((t 2).or (n.or (c.or ((t 5).and b))))))

theorem pr_matrix (a : PR f) (b : PR g) :
    PRPred (fun r z => Matrix r (f r z) (g r z)) := by
  have e := ((pr_codeTest PR.id.right).imp (pr_arStep.pre PR.id.right)).allBound b.succ
  refine ((pr_run arithT b).and ((pr_freeTest true a b).neg.and ((pr_syntax a b).and e))).of_iff ?_
  intro N l z W r i
  simp only [Matrix,Ar,r.right_pair]

theorem ar_step_std (p : Formula) : ArStep M (formulaCode p) := by
  unfold ArStep
  simp only [proj₁,proj₂,num_std,ar_std]
  cases p <;> simp [Formula.arith,formulaCode,tag,val,ar_std]

theorem matrix_std (y : ℕ) (b : Formula) : Matrix M y (formulaCode b) ↔ b.arith ∧ ¬b.free true y := by
  rw [Matrix,ar_std,free_std]
  refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,syntax_std _ _,?_⟩⟩
  intro k _ t
  exact (show formulaCode (read k) = k from (run_std canon _).mp t) ▸ ar_step_std (read k)

def T.compSchema : T :=
  let x := T.arg.fst
  let y := T.arg.snd.fst
  let b := T.arg.snd.snd.fst
  T.someS y (T.allN x (T.both (T.mem x y) b))

def T.inductionSchema : T := .fixed (inductionOn lessIndex)

def Linked (q p : α) := p = liftProg.val R q ∧ Lift R q p

def Number (u : α) :=
  let p := R.left u
  let a := R.right u
  let x := R.left a
  let y := R.left (R.right a)
  let b := R.left (R.right (R.right a))
  (PA R x ∧ Linked R (paProg.val R x) p) ∨
  Linked R (T.eval R T.inductionSchema a) p ∨
  (Matrix R y b ∧ Linked R (T.eval R T.compSchema a) p)

theorem pr_linked (a : PR f) (b : PR g) : PRPred (fun r z => Linked r (f r z) (g r z)) :=
  (b.eq (liftProg.pr.comp a)).and (pr_lift' a b)

theorem pr_Number : PRPred Number := by
  have a := PR.id.right
  have p := PR.id.left
  have pa := (pr_PA.pre a.left).and (pr_linked (paProg.pr.comp a.left) p)
  have i := pr_linked (T.inductionSchema.pr.comp a) p
  have c := (pr_matrix a.right.left a.right.right.left).and (pr_linked (T.compSchema.pr.comp a) p)
  exact pa.or (i.or c)

theorem linked_std (p q : Formula) : Linked M (formulaCode p) (formulaCode q) ↔ q = liftFormula p := by
  rw [Linked,Prog.std,read_code]
  exact ⟨fun h => formulaCode_injective h.1,fun e => e.symm ▸ ⟨rfl,lift_std p⟩⟩

theorem comp_std (x y : ℕ) (b c : Formula) :
    T.eval M T.compSchema (encode (x,y,b,c)) = formulaCode (comprehension x y b) := by
  simp only [T.compSchema,T.allN,T.both,T.arr,T.mem,T.someN,T.someS,T.conj,T.nt,T.eval,
    T.pair_std,num_std,proj₁,proj₂,encode_prod_val,encode_nat,tag,val,Nat.unpair_pair]
  rfl

theorem number_std (u : Line) : Number M (encode u) ↔ number u.2 u.1 := by
  rcases u with ⟨p,x,y,b,c⟩
  have l {A B : Type} [Encodable A] [Encodable B] (a : A) (b : B) :
      (M).left (encode (a,b)) = encode a := by rw [proj₁,encode_prod_val,tag,Nat.unpair_pair]
  have r {A B : Type} [Encodable A] [Encodable B] (a : A) (b : B) :
      (M).right (encode (a,b)) = encode b := by rw [proj₂,encode_prod_val,val,Nat.unpair_pair]
  simp only [Number,l,r,encode_nat,show ∀ q : Formula, encode q = formulaCode q from fun _ => rfl,
    pa_std,Prog.std,T.inductionSchema,T.fixed_std,comp_std,linked_std,matrix_std,true_and,number,and_assoc]

def Validate (u : α) := Run R (leafTest pr_number) u ↔ Number R u

def Tests (h : α) := ∀ i, i < R.S (top R h) → Validate R (slot R h i)

theorem pr_tests : PRPred Tests := by
  have a := pr_slot PR.id.left PR.id.right
  have b := (pr_run (leafTest pr_number) a).iff (pr_Number.pre a)
  refine (b.allBound countProg.pr.succ).of_iff ?_
  intro N l z W r i
  simp only [Tests,Validate,top,r.left_pair,r.right_pair]

theorem tests_std (h : ℕ) : Tests M h := by
  intro i _
  rw [Validate,slot_std,run_std,number_std]
  simp

def leaves : Extra checker := ⟨Tests,pr_tests,fun h _ => tests_std h⟩

def B : Parts checker := strengthen D leaves

end
end R5TranslateVerified
