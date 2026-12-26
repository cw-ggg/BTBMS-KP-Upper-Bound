import R5TranslateLowStack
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

def allAt (j : ℕ) (v z : α) := gen R 5 v (imp R (Rel R (num R j) v v) z)
def both (x y : α) := Con R (imp R x y) (imp R y x)

theorem pr_con (x : PR a) (y : PR b) : PR (fun r z => Con r (a r z) (b r z)) :=
  (pr_num 4).pair (x.pair y)
theorem pr_rel' (x : PR a) (y : PR b) (z : PR c) : PR (fun r i => Rel r (a r i) (b r i) (c r i)) :=
  (pr_num 1).pair (x.pair (y.pair z))
theorem pr_both (x : PR a) (y : PR b) : PR (fun r z => both r (a r z) (b r z)) :=
  pr_con (R5UpperTranslation.pr_imp x y) (R5UpperTranslation.pr_imp y x)
theorem pr_allAt (j : ℕ) (x : PR a) (y : PR b) : PR (fun r z => allAt r j (a r z) (b r z)) :=
  R5UpperTranslation.pr_neg (R5UpperTranslation.pr_ex 5 x (R5UpperTranslation.pr_neg
    (R5UpperTranslation.pr_imp (pr_rel' (pr_num j) x x) y)))

def Quant (j : ℕ) (n l e p q : α) :=
  let v := R.S (R.S (dep R q))
  let t := bind R j e v
  dep R p = R.S (dep R q) ∧ width R p = width R q ∧ (Update R j n e v ∧ Update R j (width R q) e v) ∧ Fits R l t q ∧
    code R e p = allAt R j v (code R t q)

theorem pr_quant (j : ℕ) (n : PR a) (l : PR b) (e : PR c) (p : PR d) (q : PR f) :
    PRPred (fun r z => Quant r j (a r z) (b r z) (c r z) (d r z) (f r z)) := by
  have v := (heightP.pr.comp q).succ.succ
  have t := pr_bind j e v
  exact ((heightP.pr.comp p).eq (heightP.pr.comp q).succ).and
    (((spanP.pr.comp p).eq (spanP.pr.comp q)).and (((pr_update j n e v).and (pr_update j (spanP.pr.comp q) e v)).and ((pr_fits l t q).and
    ((pr_code' e p).eq (pr_allAt j v (pr_code' t q))))))

def Step (n l e p : α) :=
  let t := R.left p
  let u := R.right p
  let x := R.left u
  let q := R.right u
  let y := R.left q
  let z := R.right q
  let A := fun i j => dep R p = R.zero ∧ MaxEq (R.S i) (R.S j) (width R p)
  let o := code R e p
  (t = num R 0 → A x q ∧ o = Eqn R (dest R 0 e x) (dest R 0 e q)) ∧
  (t = num R 1 → A y z ∧
    (x = R.zero → o = Rel R (num R 4) (dest R 1 e y) (dest R 2 e z)) ∧
    (x ≠ R.zero → o = Rel R (R.S (R.S (R.S (R.S x)))) (dest R 0 e y) (dest R 0 e z))) ∧
  (t = num R 2 → A x q ∧ o = Rel R (num R 3) (dest R 0 e x) (dest R 1 e q)) ∧
  (t = num R 3 → Fits R l e u ∧ dep R p = dep R u ∧ width R p = width R u ∧ o = neg R (code R e u)) ∧
  (t = num R 4 → Fits R l e x ∧ Fits R l e q ∧ MaxEq (dep R x) (dep R q) (dep R p) ∧
    MaxEq (width R x) (width R q) (width R p) ∧ o = Con R (code R e x) (code R e q)) ∧
  (t = num R 5 → Quant R 0 n l e p q) ∧
  (t = num R 6 → (x=R.zero → Quant R 1 n l e p q) ∧ (x≠R.zero → Quant R 2 n l e p q))

theorem pr_step (n : PR a) (l : PR b) (e : PR c) (p : PR d) :
    PRPred (fun r z => Step r (a r z) (b r z) (c r z) (d r z)) := by
  have tag (k) := p.left.eq (pr_num k)
  have u := p.right
  have x := u.left
  have q := u.right
  have h {i : Func} (r : PR i) := heightP.pr.comp r
  have w {i : Func} (r : PR i) := spanP.pr.comp r
  have atom {i j : Func} (r : PR i) (s : PR j) := ((h p).eq PR.zero).and (pr_max r.succ s.succ (w p))
  have o := pr_code' e p
  have k0 := (atom x q).and (o.eq ((pr_num 0).pair ((pr_dest 0 e x).pair (pr_dest 0 e q))))
  have iz := x.eq PR.zero
  have k1 := (atom q.left q.right).and ((iz.imp (o.eq (pr_rel' (pr_num 4) (pr_dest 1 e q.left)
    (pr_dest 2 e q.right)))).and (iz.neg.imp (o.eq (pr_rel' x.succ.succ.succ.succ
    (pr_dest 0 e q.left) (pr_dest 0 e q.right)))))
  have k2 := (atom x q).and (o.eq (pr_rel' (pr_num 3) (pr_dest 0 e x) (pr_dest 1 e q)))
  have k3 := (pr_fits l e u).and (((h p).eq (h u)).and (((w p).eq (w u)).and
    (o.eq (R5UpperTranslation.pr_neg (pr_code' e u)))))
  have k4 := (pr_fits l e x).and ((pr_fits l e q).and ((pr_max (h x) (h q) (h p)).and
    ((pr_max (w x) (w q) (w p)).and (o.eq (pr_con (pr_code' e x) (pr_code' e q))))))
  have k6 := (iz.imp (pr_quant 1 n l e p q)).and (iz.neg.imp (pr_quant 2 n l e p q))
  exact ((tag 0).imp k0).and (((tag 1).imp k1).and (((tag 2).imp k2).and (((tag 3).imp k3).and
    (((tag 4).imp k4).and (((tag 5).imp (pr_quant 0 n l e p q)).and ((tag 6).imp k6))))))

theorem allAt_std (j v : ℕ) (p : Formula) : allAt M j v (formulaCode p) = formulaCode (Tagged.sortedAll j v p) := by
  simp only [allAt,gen,ex,imp,R5TranslateVerified.Rel,neg,Tagged.sortedAll,Tagged.tag,Formula.all,Formula.imp,formulaCode,
    T.pair_std,num_std]

theorem both_std (p q : Formula) : both M (formulaCode p) (formulaCode q) = formulaCode (Tagged.both p q) := by
  rw [both,imp_std,imp_std]; rfl

theorem step_std (n l : ℕ) (e : Stacks) (p : Formula) (h : limit p e < l) :
    Step M n l (encode e) (formulaCode p) := by
  have Z : (M).zero = 0 := rfl
  have upd (j : ℕ) (s : j ≤ 2) (m x : ℕ) := update_std j s m e x
  unfold Step
  simp only [proj₁,proj₂,tag,val,num_std,Z]
  cases p with
  | eq x y =>
    rw [show (formulaCode (.eq x y)).unpair = (0,Nat.pair x y) by rw [formulaCode,Nat.unpair_pair]]

    all_goals simp (disch:=decide) [maxEq_std,T.succ_std,height,span,R5UpperChecker.trans]
    rfl
  | rel i x y =>
    rw [show (formulaCode (.rel i x y)).unpair = (1,Nat.pair i (Nat.pair x y)) by rw [formulaCode,Nat.unpair_pair]]
    cases i

    all_goals simp (disch:=decide) [maxEq_std,T.succ_std,height,span,R5UpperChecker.trans]
    all_goals first | rfl | simp [slotAt,slots,R5TranslateVerified.Rel,T.pair_std,num_std,formulaCode,Nat.add_comm 4]
  | mem x y =>
    rw [show (formulaCode (.mem x y)).unpair = (2,Nat.pair x y) by rw [formulaCode,Nat.unpair_pair]]

    all_goals simp (disch:=decide) [maxEq_std,T.succ_std,height,span,R5UpperChecker.trans]
    rfl
  | neg q =>
    rw [show (formulaCode (.neg q)).unpair = (3,formulaCode q) by rw [formulaCode,Nat.unpair_pair]]
    all_goals simp [limit] at h
    all_goals simp (disch:=decide) [ height,span,R5UpperChecker.trans,h]
    all_goals rfl
  | and q r =>
    rw [show (formulaCode (.and q r)).unpair = (4,Nat.pair (formulaCode q) (formulaCode r)) by rw [formulaCode,Nat.unpair_pair]]
    all_goals simp [limit] at h
    all_goals simp (disch:=decide) [maxEq_std,height,span,R5UpperChecker.trans,h]
    all_goals rfl
  | ex i q =>
    rw [show (formulaCode (.ex i q)).unpair = (5,Nat.pair i (formulaCode q)) by rw [formulaCode,Nat.unpair_pair]]
    all_goals simp [limit] at h
    all_goals simp (disch:=decide) [Quant,T.succ_std,upd,height,span,R5UpperChecker.trans,h]
    all_goals exact (allAt_std _ _ _).symm
  | exSet i q =>
    rw [show (formulaCode (.exSet i q)).unpair = (6,Nat.pair i (formulaCode q)) by rw [formulaCode,Nat.unpair_pair]]
    cases i
    all_goals simp [limit] at h
    all_goals simp (disch:=decide) [Quant,T.succ_std,upd,height,span,R5UpperChecker.trans,h]
    all_goals exact (allAt_std _ _ _).symm

def Forest (l n : α) := ∀ p, p < n → IsCode R p →
  ∀ e, e < l → roof R e p < l → Step R n l e p

theorem pr_forest (l : PR a) (n : PR b) : PRPred (fun r z => Forest r (a r z) (b r z)) := by
  have p := PR.id.left.right
  have e := PR.id.right
  have t := l.comp PR.id.left
  have v := t.comp PR.id.left
  have h := ((limitP.pr.comp (e.pair p)).lt v).imp (pr_step (n.comp PR.id.left.left) v e p)
  refine (((pr_codeTest PR.id.right).imp (h.allBound t)).allBound n).of_iff ?_
  intro N l z W r j
  simp only [Forest,roof,r.left_pair,r.right_pair]

theorem forest_std (l n : ℕ) : Forest M l n := by
  intro p _ a e _ t
  have hp : formulaCode (read p) = p := (run_std canon p).mp a
  have he := encode_ofNat (α:=Stacks) e
  rw [← hp,← he] at t ⊢
  rw [roof_std] at t
  exact step_std n l _ _ t

def Checked (e p : α) := let l := R.S (roof R e p)
  Syntax R R.zero p ∧ Fits R l e p ∧ Forest R l (R.S p)

theorem pr_checked (e : PR a) (p : PR b) : PRPred (fun r z => Checked r (a r z) (b r z)) := by
  have l := (limitP.pr.comp (e.pair p)).succ
  exact (pr_syntax PR.zero p).and ((pr_fits l e p).and (pr_forest l p.succ))

theorem checked_std (e : Stacks) (p : Formula) : Checked M (encode e) (formulaCode p) :=
  ⟨syntax_std _ _,(fits_std _ _ _).mpr (by rw [roof_std]; exact Nat.lt_succ_self _),forest_std _ _⟩
end
end R5TranslateLow
