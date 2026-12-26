import R5UpperCheckerEmbed

/-! 数量词限制、两类自由变量和逻辑公理的有限真值表。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5UpperChecker
open OneY.PairPTO.ACA.Second Formula
noncomputable section
open scoped Classical

macro "pr_b" : tactic => `(tactic| first
  | with_reducible first
    | apply Primrec.and.comp | apply Primrec.or.comp | apply Primrec.not.comp
    | apply Primrec.cond | apply PrimrecPred.decide | apply Primrec.beq.comp
  | prc | apply PrimrecPred.decide)

theorem pr_arith : PrimrecPred Formula.arith := by
  refine ⟨fun _ => Classical.propDecidable _,?_⟩
  apply simple _ (fun z =>
    let b := z.2.getD 0 false
    if op z.1 < 3 then true else if op z.1 = 4 then b && z.2.getD 1 false else
    if op z.1 = 6 then false else b)
  · unfold op
    repeat' pr_b
  intro p
  cases p <;> rw [Bool.eq_iff_iff,decide_eq_true_eq] <;> simp [arith,calls,op,inside,left,right,fst,snd,arg,formulaCode,tag,val,read_code]

theorem pr_free : PrimrecPred (fun z : (Bool × ℕ) × Formula => z.2.free z.1.1 z.1.2) := by
  refine ⟨fun _ => Classical.propDecidable _,?_⟩
  apply fold _ (fun z => (z.1,z.1)) (fun z =>
    let p := z.1.2
    let s := z.1.1.1
    let x := z.1.1.2
    let b := z.2.getD 0 false
    if op p = 0 then decide (s=false ∧ (x=fst p ∨ x=snd p)) else
    if op p = 1 then decide (s=false ∧ (x=tag (snd p) ∨ x=val (snd p))) else
    if op p = 2 then if s then decide (x=snd p) else decide (x=fst p) else
    if op p = 3 then b else if op p = 4 then b || z.2.getD 1 false else
    if op p = 5 then decide (s=true ∨ ¬x=fst p) && b else decide (s=false ∨ ¬x=fst p) && b)
  · exact Primrec.fst.pair Primrec.fst
  · simp only [op,fst,snd,arg]
    repeat' pr_b
  rintro ⟨s,x⟩ p
  cases p <;> cases s <;>
    rw [Bool.eq_iff_iff,decide_eq_true_eq] <;> simp [free,calls,op,inside,left,right,fst,snd,arg,formulaCode,tag,val,read_code]

noncomputable def vals : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (vals n).map (false :: ·) ++ (vals n).map (true :: ·)

theorem pr_vals : Primrec vals := by
  let f := fun (_ : ℕ) (l : List (List Bool)) => l.map (false :: ·) ++ l.map (true :: ·)
  have g (b : Bool) : Primrec (fun z : ℕ × List (List Bool) => z.2.map (b :: ·)) :=
    Primrec.list_map Primrec.snd (g:=fun _ t => b::t) (.mk (Primrec.list_cons.comp (Primrec.const b) Primrec.snd))
  apply (Primrec.nat_rec₁ (f:=f) [[]] (.mk (Primrec.list_append.comp (g false) (g true)))).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [ih]; rfl

theorem table (n : ℕ) (v : ℕ → Bool) : ∃ l ∈ vals n, ∀ i < n, l.getD i false = v i := by
  induction n generalizing v with
  | zero => exact ⟨[],by simp [vals],by simp⟩
  | succ n ih =>
    obtain ⟨l,h,k⟩ := ih (fun i => v (i+1))
    refine ⟨v 0::l,by cases t : v 0 <;> simp [vals,h],?_⟩
    rintro (_|i) a
    · rfl
    exact k i (Nat.lt_of_succ_lt_succ a)

def row (l : List Bool) (p : Formula) := l.getD (formulaCode p) false

theorem pr_eval : Primrec (fun z : List Bool × Formula => z.2.boolEval (row z.1)) := by
  apply fold _ (fun z => (z.1,z.1)) (fun z =>
    if op z.1.2 = 3 then !(z.2.getD 0 false) else
    if op z.1.2 = 4 then z.2.getD 0 false && z.2.getD 1 false else row z.1.1 z.1.2)
  · exact Primrec.fst.pair Primrec.fst
  · unfold op row
    repeat' pr_b
  intro l p
  cases p <;> simp [boolEval,calls,op,inside,left,right,fst,snd,arg,formulaCode,tag,val,read_code]

theorem eval_eq (p : Formula) (v w : Formula → Bool)
    (h : ∀ q, formulaCode q ≤ formulaCode p → v q = w q) : p.boolEval v = p.boolEval w := by
  induction p with
  | neg p ih =>
    have e : formulaCode p < formulaCode p.neg := lt 3 _ (by decide)
    rw [boolEval,boolEval,ih fun q u => h q (u.trans e.le)]
  | and p q ih jh =>
    have e : Nat.pair (formulaCode p) (formulaCode q) < formulaCode (p.and q) := lt 4 _ (by decide)
    rw [boolEval,boolEval,ih fun a u => h a (u.trans ((Nat.left_le_pair _ _).trans e.le)),
      jh fun a u => h a (u.trans ((Nat.right_le_pair _ _).trans e.le))]
  | _ => exact h _ le_rfl

theorem pr_taut : PrimrecPred Formula.taut := by
  have h : PrimrecRel (fun l p => boolEval (row l) p = true) :=
    Primrec.eq.comp pr_eval (Primrec.const true)
  refine (h.forall_mem_list.comp (pr_vals.comp (Primrec.succ.comp pr_code)) Primrec.id).of_eq ?_
  intro p
  rw [taut_iff]
  constructor
  · intro a v
    obtain ⟨l,m,r⟩ := table (formulaCode p+1) (fun n => v (read n))
    rw [eval_eq p v (row l) (fun q u => by
      unfold row
      rw [r _ (Nat.lt_succ_of_le u),read_code])]
    exact a _ m
  exact fun a l _ => a (row l)

end
end R5UpperChecker
