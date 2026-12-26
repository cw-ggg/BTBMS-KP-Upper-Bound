import R5UpperCheckerRec

/-! 三类句法的辅助表示。关系 0 留给族隶属，备用量词标记 1 表示族量词。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5UpperChecker
open OneY.PairPTO.ACA.Second GapStudy GapStudy.ThreeSort
noncomputable section

noncomputable def put : Low → Formula
  | .eq x y => .eq x y
  | .rel i x y => .rel (i+1) x y
  | .mem x y => .mem x y
  | .elem x y => .rel 0 x y
  | .neg p => .neg (put p)
  | .and p q => .and (put p) (put q)
  | .all .num p => .ex 0 (put p)
  | .all .real p => .exSet 0 (put p)

noncomputable def low : Formula → Low
  | .eq x y => .eq x y
  | .rel 0 x y => .elem x y
  | .rel (i+1) x y => .rel i x y
  | .mem x y => .mem x y
  | .neg p => .neg (low p)
  | .and p q => .and (low p) (low q)
  | .ex _ p => .all .num (low p)
  | .exSet _ p => .all .real (low p)

theorem low_put (p : Low) : low (put p) = p := by
  induction p with
  | all k p h => cases k <;> simp [low,put,h]
  | _ => simp [low,put, *]

noncomputable def emit : Full → Formula
  | .low p => put p
  | .neg p => .neg (emit p)
  | .and p q => .and (emit p) (emit q)
  | .all .num p => .ex 0 (emit p)
  | .all .real p => .exSet 0 (emit p)
  | .allF p => .exSet 1 (emit p)

macro "rec_pr" : tactic => `(tactic| (simp only [op,left,right,inside,fst,snd,arg]; repeat' prc))

theorem pr_low : Primrec (fun p => put (low p)) := by
  apply simple _ (fun z =>
    let b := z.2.getD 0 (.eq 0 0)
    if op z.1 < 3 then z.1 else if op z.1 = 3 then .neg b else
    if op z.1 = 4 then .and b (z.2.getD 1 (.eq 0 0)) else
    if op z.1 = 5 then .ex 0 b else .exSet 0 b)
  · rec_pr
  intro p
  cases p with
  | rel r x y => cases r <;> simp [op,formulaCode,tag,low,put]
  | _ => simp [calls,op,inside,left,right,fst,snd,arg,formulaCode,tag,val,read_code,low,put]

noncomputable def height : Formula → ℕ
  | .neg p => height p
  | .and p q => max (height p) (height q)
  | .ex _ p | .exSet _ p => height p + 1
  | _ => 0

noncomputable def span : Formula → ℕ
  | .eq x y | .mem x y | .rel _ x y => max x y + 1
  | .neg p | .ex _ p | .exSet _ p => span p
  | .and p q => max (span p) (span q)

theorem pr_height : Primrec height := by
  apply simple _ (fun z =>
    let b := z.2.getD 0 0
    if op z.1 < 3 then 0 else if op z.1 = 3 then b else
    if op z.1 = 4 then max b (z.2.getD 1 0) else b + 1)
  · rec_pr
  intro p
  cases p <;> simp [calls,op,inside,left,right,fst,snd,arg,formulaCode,tag,val,read_code,height]

theorem pr_span : Primrec span := by
  apply simple _ (fun z =>
    let p := z.1
    let b := z.2.getD 0 0
    if op p = 1 then max (tag (snd p)) (val (snd p)) + 1 else
    if op p < 3 then max (fst p) (snd p) + 1 else
    if op p = 4 then max b (z.2.getD 1 0) else b)
  · rec_pr
  intro p
  cases p <;> simp [calls,op,inside,left,right,fst,snd,arg,formulaCode,tag,val,read_code,span]

@[simp] theorem height_put (p : Low) : height (put p) = Tagged.lowDepth p := by
  induction p with
  | all k p h => cases k <;> simp [height,put,Tagged.lowDepth,h]
  | _ => simp [height,put,Tagged.lowDepth, *]

@[simp] theorem span_put (p : Low) : span (put p) = Tagged.lowWidth p := by
  induction p with
  | all k p h => cases k <;> simp [span,put,Tagged.lowWidth,h]
  | _ => simp [span,put,Tagged.lowWidth, *]

@[simp] theorem height_emit (p : Full) : height (emit p) = Tagged.depth p := by
  induction p with
  | all k p h => cases k <;> simp [height,emit,Tagged.depth,h]
  | _ => simp [height,emit,Tagged.depth, *]

@[simp] theorem span_emit (p : Full) : span (emit p) = Tagged.width p := by
  induction p with
  | all k p h => cases k <;> simp [span,emit,Tagged.width,h]
  | _ => simp [span,emit,Tagged.width, *]

/-! 低型递归模式的数参数避开两个标记，族槽 0 是历史。 -/
def up (b i : ℕ) := if i < b then i else i + 2

theorem lift_up (b : ℕ) : Env.lift (up b) = up (b+1) := by
  funext i
  cases i <;> simp [Env.lift,up]; split <;> omega

def topShift (i : ℕ) := if i = 0 then 0 else i+3

theorem pr_bodyAux : Primrec (fun z : ℕ × Formula =>
    put (((low z.2).renameN (up z.1)).rename (GapNext.Weak.Syntax.skip 3))) := by
  apply fold _ (fun z => (if op z.2 = 5 then z.1+1 else z.1,z.1)) (fun z =>
    let p := z.1.2
    let a := z.1.1
    let b := z.2.getD 0 (.eq 0 0)
    if op p = 0 then .eq (up a (fst p)) (up a (snd p)) else
    if op p = 1 then
      if fst p = 0 then .rel 0 (tag (snd p)) (topShift (val (snd p))) else
      .rel (fst p) (up a (tag (snd p))) (up a (val (snd p))) else
    if op p = 2 then .mem (up a (fst p)) (snd p) else
    if op p = 3 then .neg b else if op p = 4 then .and b (z.2.getD 1 (.eq 0 0)) else
    if op p = 5 then .ex 0 b else .exSet 0 b)
  · rec_pr
  · unfold up topShift
    rec_pr
  intro a p
  cases p with
  | rel r x y => cases r <;> cases y <;>
      simp [op,fst,snd,arg,formulaCode,tag,val,low,put,topShift,Low.rename,Low.renameN,GapNext.Weak.Syntax.skip]
  | _ => simp [calls,op,inside,left,right,fst,snd,arg,formulaCode,tag,val,read_code,low,put,
      Low.rename,Low.renameN,lift_up]

theorem pr_body : Primrec (fun p => put (RealClock.Syntax.body (low p))) := by
  have e : up 0 = (· + 2) := by funext i; simp [up]
  exact (pr_bodyAux.comp ((Primrec.const 0).pair Primrec.id)).of_eq fun p => by
    simp only [RealClock.Syntax.body,e,id]

theorem pr_clock : Primrec (fun p => emit (RealClock.Syntax.axiomFor (low p))) := by
  simp only [RealClock.Syntax.axiomFor,RealClock.Syntax.solve,Full.exF,Low.iff,Low.imp,emit,put]
  repeat' first | with_reducible exact pr_body | pr_f

end
end R5UpperChecker
