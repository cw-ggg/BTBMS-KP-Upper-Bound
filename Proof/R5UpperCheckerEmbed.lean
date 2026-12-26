import R5UpperCheckerStatement
import R5AdmissibleRootProof

/-! 原 arithmetic.embed 的具名变量和实数变量分栈处理。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5UpperChecker
open OneY.PairPTO.ACA.Second GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OmegaY.PTO.Gap
open R5AdmissibleRoot (NoPath)
noncomputable section

noncomputable def idx : List ℕ → ℕ → ℕ
  | [], i => i
  | x::l, i => if i = x then 0 else idx l i + 1

theorem pr_idx : Primrec₂ idx := by
  apply Primrec₂.mk
  apply (Primrec.list_rec Primrec.fst Primrec.snd (h:=fun z u =>
    if z.2 = u.1 then 0 else u.2.2 + 1) (by apply Primrec₂.mk; repeat' prc)).of_eq
  rintro ⟨l,i⟩
  induction l <;> simp [idx, *]

@[simp] theorem idx_cons (x : ℕ) (l : List ℕ) : idx (x::l) = shift (idx l) x := by
  funext i
  by_cases e : i=x <;> simp [idx,shift,e]

abbrev Vars := List ℕ × List ℕ

theorem pr_embed : Primrec (fun z : Vars × Formula => put (embed z.2 (idx z.1.1) (idx z.1.2))) := by
  apply fold _ (fun z => ((if op z.2 = 5 then (fst z.2::z.1.1,z.1.2) else
     if op z.2 = 6 then (z.1.1,fst z.2::z.1.2) else z.1),z.1)) (fun z =>
    let p := z.1.2
    let a := z.1.1
    let b := z.2.getD 0 (.eq 0 0)
    if op p = 0 then .eq (idx a.1 (fst p)) (idx a.1 (snd p)) else
    if op p = 1 then .rel (fst p+1) (idx a.1 (tag (snd p))) (idx a.1 (val (snd p))) else
    if op p = 2 then .mem (idx a.1 (fst p)) (idx a.2 (snd p)) else
    if op p = 3 then .neg b else if op p = 4 then .and b (z.2.getD 1 (.eq 0 0)) else
    if op p = 5 then .neg (.ex 0 (.neg b)) else .neg (.exSet 0 (.neg b)))
  · simp only [op,fst,arg]
    apply Primrec.pair
    · apply Primrec.ite
      · repeat' prc
      · repeat' prc
      · apply Primrec.ite <;> repeat' prc
    exact Primrec.fst
  · simp only [op,fst,snd,arg]
    repeat' first | with_reducible apply pr_idx.comp | prc
  intro a p
  cases p <;> simp [calls,op,left,right,inside,fst,snd,arg,formulaCode,tag,val,read_code,embed,put]

theorem pr_lift : Primrec liftFormula := by
  apply statement_pr (p:=fun p => .low (embed p id id))
  exact pr_embed.comp ((Primrec.const ([],[])).pair Primrec.id)

def domainAt (n : ℕ) : Option ℕ := if n = 0 then none else some (n-1)

theorem orig (d : Option ℕ) : domainAt (d.elim 0 Nat.succ) = d := by
  cases d <;> simp [domainAt]

def last (e : ℕ) := NoPath (domainAt (tag e)) (val e)

theorem last_pair (d : Option ℕ) (r : ℕ) :
    last (Nat.pair (d.elim 0 Nat.succ) r) = NoPath d r := by
  simp [last,tag,val,orig]

theorem pr_domain (x : ℕ) : Primrec (fun e => Descent.domain (domainAt (tag e)) x) := by
  refine (Primrec.ite (Primrec.eq.comp pr_tag (Primrec.const 0)) (Primrec.const (Formula.eq x x))
    (pr_rel (Primrec.nat_sub.comp pr_tag (Primrec.const 1)) (Primrec.const x) (Primrec.const x))).of_eq ?_
  intro e
  by_cases h : tag e = 0 <;> simp [Descent.domain,domainAt,h]

theorem pr_last : Primrec last := by
  unfold last NoPath Descent.descending Descent.edge Formula.all Formula.imp
  apply pr_lift.comp
  repeat' first | with_reducible exact pr_domain _ | with_reducible exact pr_val | pr_f

end
end R5UpperChecker
