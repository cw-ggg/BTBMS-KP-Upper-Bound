import R5UpperKBTruth
import R5UpperChecker

/-! 对任意内部码核对构造子、真子式的严格下降和自由变量递推。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5UpperTranslation
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperChecker R5UpperKB.Machine
open Raw (PR PRPred Func)
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
variable {f g : Func} {P : ℕ → Prop}

def Run (a : Test P) (z : α) := R.run a.code z R.one

theorem pr_run (a : Test P) (p : PR f) : PRPred (fun r z => Run r a (f r z)) :=
  (show PRPred (fun r z => Run r a z) from ⟨_,a.ns,fun _ _ => Iff.rfl⟩).pre p

local notation "M" => RawModel.standardModel

theorem run_std (a : Test P) (z : ℕ) : Run M a z ↔ P z := by
  change 1 ∈ a.code.eval z ↔ _
  rw [a.eval,Part.mem_some_iff]
  split <;> simp_all

noncomputable def num : ℕ → α
  | 0 => R.zero
  | n+1 => R.S (num n)

theorem pr_num (i : ℕ) : PR (fun r _ => num r i) := by
  induction i with
  | zero => exact PR.zero
  | succ _ ih => exact ih.succ

theorem num_std (i : ℕ) : num M i = i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [num,ih]; rfl

def canon : Test (fun k => formulaCode (read k) = k) :=
  test (Primrec.eq.comp pr_norm Primrec.id)

def freeTest (s : Bool) : Test (fun z => (read (val z)).free s (tag z)) :=
  test (free_pr (Primrec.const s) pr_tag (pr_read.comp pr_val))

def IsCode (k : α) := Run R canon k

def Free (s : Bool) (x k : α) := Run R (freeTest s) (R.pair x k)

theorem pr_codeTest (p : PR f) : PRPred (fun r z => IsCode r (f r z)) := pr_run canon p

theorem pr_freeTest (s : Bool) (a : PR f) (b : PR g) :
    PRPred (fun r z => Free r s (f r z) (g r z)) := pr_run (freeTest s) (a.pair b)

theorem isCode_std (p : Formula) : IsCode M (formulaCode p) :=
  (run_std canon _).mpr (by rw [read_code])

theorem free_std (s : Bool) (x : ℕ) (p : Formula) :
    Free M s x (formulaCode p) ↔ p.free s x := by
  change Run M (freeTest s) (Nat.pair x (formulaCode p)) ↔ _
  rw [run_std]; simp only [tag,val,Nat.unpair_pair,read_code]

def Child (k b : α) := b < k ∧ IsCode R b

/-- 两种变量同查。只对已标为公式的码要求有七种合法形状之一。 -/
def Inspect (x k : α) :=
  let t := R.left k
  let u := R.right k
  let a := R.left u
  let b := R.right u
  let n := Free R false x k
  let s := Free R true x k
  (t = num R 0 ∧ (n ↔ x=a ∨ x=b) ∧ ¬s) ∨
  (t = num R 1 ∧ (n ↔ x=R.left b ∨ x=R.right b) ∧ ¬s) ∨
  (t = num R 2 ∧ (n ↔ x=a) ∧ (s ↔ x=b)) ∨
  (t = num R 3 ∧ Child R k u ∧ (n ↔ Free R false x u) ∧ (s ↔ Free R true x u)) ∨
  (t = num R 4 ∧ Child R k a ∧ Child R k b ∧
    (n ↔ Free R false x a ∨ Free R false x b) ∧ (s ↔ Free R true x a ∨ Free R true x b)) ∨
  (t = num R 5 ∧ Child R k b ∧ (n ↔ ¬x=a ∧ Free R false x b) ∧ (s ↔ Free R true x b)) ∨
  (t = num R 6 ∧ Child R k b ∧ (n ↔ Free R false x b) ∧ (s ↔ ¬x=a ∧ Free R true x b))

theorem pr_inspect (p : PR f) (q : PR g) :
    PRPred (fun r z => Inspect r (f r z) (g r z)) := by
  have a := q.right.left
  have b := q.right.right
  have n := pr_freeTest false p q
  have s := pr_freeTest true p q
  have c := (q.right.lt q).and (pr_codeTest q.right)
  have ca := (a.lt q).and (pr_codeTest a)
  have cb := (b.lt q).and (pr_codeTest b)
  have na := pr_freeTest false p a
  have nb := pr_freeTest false p b
  have sa := pr_freeTest true p a
  have sb := pr_freeTest true p b
  have tag (i) := q.left.eq (pr_num i)
  have eq := (tag 0).and ((n.iff ((p.eq a).or (p.eq b))).and s.neg)
  have rel := (tag 1).and ((n.iff ((p.eq b.left).or (p.eq b.right))).and s.neg)
  have mem := (tag 2).and ((n.iff (p.eq a)).and (s.iff (p.eq b)))
  have neg := (tag 3).and (c.and ((n.iff (pr_freeTest false p q.right)).and
    (s.iff (pr_freeTest true p q.right))))
  have con := (tag 4).and (ca.and (cb.and ((n.iff (na.or nb)).and (s.iff (sa.or sb)))))
  have ex := (tag 5).and (cb.and ((n.iff ((p.eq a).neg.and nb)).and (s.iff sb)))
  have set := (tag 6).and (cb.and ((n.iff nb).and (s.iff ((p.eq a).neg.and sb))))
  exact eq.or (rel.or (mem.or (neg.or (con.or (ex.or set)))))

theorem inspect_std (x : ℕ) (p : Formula) : Inspect M x (formulaCode p) := by
  have l (u : ℕ) : (M).left u = u.unpair.1 := rfl
  have r (u : ℕ) : (M).right u = u.unpair.2 := rfl
  have ne (p : Formula) : Child M (Nat.pair 3 (formulaCode p)) (formulaCode p) :=
    ⟨R5UpperChecker.lt 3 _ (by decide),isCode_std p⟩
  have ca (p : Formula) (b : ℕ) : Child M (Nat.pair 4 (Nat.pair (formulaCode p) b)) (formulaCode p) :=
    ⟨(Nat.left_le_pair _ _).trans_lt (R5UpperChecker.lt 4 _ (by decide)),isCode_std p⟩
  have cb (t i : ℕ) (p : Formula) (ht : 0 < t) :
      Child M (Nat.pair t (Nat.pair i (formulaCode p))) (formulaCode p) :=
    ⟨(Nat.right_le_pair _ _).trans_lt (R5UpperChecker.lt _ _ ht),isCode_std p⟩
  unfold Inspect
  simp only [l,r,num_std,free_std]
  cases p <;> simp (disch:=decide) [Formula.free,formulaCode,free_std,ne,ca,cb]

def Syntax (x p : α) := IsCode R p ∧ ∀ k, k < R.S p → IsCode R k → Inspect R x k

theorem pr_syntax (p : PR f) (q : PR g) :
    PRPred (fun r z => Syntax r (f r z) (g r z)) := by
  have u := pr_inspect (p.comp PR.id.left) PR.id.right
  refine ((pr_codeTest q).and (((pr_codeTest PR.id.right).imp u).allBound q.succ)).of_iff ?_
  intro N l z W r i
  simp only [Syntax,r.left_pair,r.right_pair]

theorem syntax_std (x : ℕ) (p : Formula) : Syntax M x (formulaCode p) := by
  refine ⟨isCode_std p,fun k _ h => ?_⟩
  have e : formulaCode (read k) = k := (run_std canon k).mp h
  exact e ▸ inspect_std x (read k)

end
end R5UpperTranslation
