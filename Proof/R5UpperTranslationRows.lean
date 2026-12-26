import R5UpperTranslationSyntax

/-! 同一原码的倒序行、前缀及实际推理分支。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5UpperTranslation
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperChecker R5UpperKB.Machine Encodable
open Raw (PR PRPred Func)
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
variable {f g k : Func}
local notation "M" => RawModel.standardModel

def blank : Line := (.eq 0 0,0,0,.eq 0 0,.eq 0 0)

/-- 用唯一确定的表隔离末句的展开。 -/
theorem table_exists (h : ℕ) : ∃ l : Rows, l = (rows (tag h) (val h)).reverse := ⟨_,rfl⟩

def allRows (h : ℕ) := (table_exists h).choose

theorem allRows_eq (h : ℕ) : allRows h = (rows (tag h) (val h)).reverse := (table_exists h).choose_spec

theorem pr_allRows : Primrec allRows := by
  rw [show allRows = fun h => (rows (tag h) (val h)).reverse from funext allRows_eq]
  have a := pr_payload.comp pr_tag
  exact Primrec.list_reverse.comp (Primrec.list_cons.comp
    ((pr_last.comp pr_val).pair (Primrec.fst.comp a)) (Primrec.snd.comp a))

def countProg : Prog (fun h => (payload (tag h)).2.length) :=
  build (Primrec.list_length.comp (Primrec.snd.comp (pr_payload.comp pr_tag)))

def slotProg : Prog (fun z => encode ((allRows (tag z)).getD (val z) blank)) :=
  build (Primrec.encode.comp (pr_get blank (pr_allRows.comp pr_tag) pr_val))

def prefixProg : Prog (fun z => encode (((allRows (tag z)).take (val z)).reverse)) :=
  build (Primrec.encode.comp (Primrec.list_reverse.comp (Primrec.list_take.comp pr_val
    (pr_allRows.comp pr_tag))))

def lastProg : Prog (fun e => formulaCode (last e)) := build (pr_code.comp pr_last)

def top (h : α) := countProg.val R h
def slot (h i : α) := slotProg.val R (R.pair h i)
def cells (h i : α) := prefixProg.val R (R.pair h i)
def stmt (h i : α) := R.left (slot R h i)

theorem pr_slot (p : PR f) (q : PR g) :
    PR (fun r z => slot r (f r z) (g r z)) := slotProg.pr.comp (p.pair q)

theorem pr_cells (p : PR f) (q : PR g) :
    PR (fun r z => cells r (f r z) (g r z)) := prefixProg.pr.comp (p.pair q)

theorem slot_std (h i : ℕ) : slot M h i = encode ((allRows h).getD i blank) := by
  change slotProg.val M (Nat.pair h i) = _
  rw [slotProg.std]; simp only [tag,val,Nat.unpair_pair]

theorem cells_std (h i : ℕ) : cells M h i = encode (((allRows h).take i).reverse) := by
  change prefixProg.val M (Nat.pair h i) = _
  rw [prefixProg.std]; simp only [tag,val,Nat.unpair_pair]

def leafTest {B : Aux → Formula → Prop} (b : PrimrecRel B) :
    Test (fun z => let r := (decode (α:=Line) z).getD blank; B r.2 r.1) := by
  have q : Primrec (fun z => (decode (α:=Line) z).getD blank) :=
    Primrec.option_getD.comp Primrec.decode (Primrec.const _)
  exact test (b.comp (Primrec.snd.comp q) (Primrec.fst.comp q))

def Leaf (u : α) := Run R (leafTest pr_number) u ∨ Run R (leafTest pr_sorts) u ∨
  Run R (leafTest pr_logic) u

def neg (a : α) := R.pair (num R 3) a
def imp (a b : α) := neg R (R.pair (num R 4) (R.pair a (neg R b)))
def ex (t : ℕ) (x b : α) := R.pair (num R t) (R.pair x b)
def gen (t : ℕ) (x b : α) := neg R (ex R t x (neg R b))

def Prior (h i p : α) := ∃ j, j < i ∧ stmt R h j = p

def Row (h i u : α) :=
  let p := R.left u
  let a := R.right u
  let x := R.left a
  let b := R.left (R.right (R.right a))
  let c := R.right (R.right (R.right a))
  Syntax R x p ∧ Syntax R x b ∧ Syntax R x c ∧
  (Leaf R u ∨
   (Prior R h i b ∧ Prior R h i (imp R b p)) ∨
   (Prior R h i b ∧ (p = gen R 5 x b ∨ p = gen R 6 x b)) ∨
   (Prior R h i (imp R b c) ∧
    ((¬Free R false x c ∧ p = imp R (ex R 5 x b) c) ∨
     (¬Free R true x c ∧ p = imp R (ex R 6 x b) c))))

theorem pr_prior (p : PR f) (q : PR g) (a : PR k) :
    PRPred (fun r z => Prior r (f r z) (g r z) (k r z)) := by
  have b := (pr_slot (p.comp PR.id.left) PR.id.right).left
  refine ((b.eq (a.comp PR.id.left)).exBound q).of_iff ?_
  intro N l z W r i
  simp only [Prior,stmt,r.left_pair,r.right_pair]

theorem pr_neg (p : PR f) : PR (fun r z => neg r (f r z)) := (pr_num 3).pair p

theorem pr_imp (p : PR f) (q : PR g) : PR (fun r z => imp r (f r z) (g r z)) :=
  pr_neg ((pr_num 4).pair (p.pair (pr_neg q)))

theorem pr_ex (t : ℕ) (p : PR f) (q : PR g) : PR (fun r z => ex r t (f r z) (g r z)) :=
  (pr_num t).pair (p.pair q)

theorem pr_row (e : PR f) (i : PR g) (u : PR k) :
    PRPred (fun r z => Row r (f r z) (g r z) (k r z)) := by
  have p := u.left
  have x := u.right.left
  have b := u.right.right.right.left
  have c := u.right.right.right.right
  have l := (pr_run (leafTest pr_number) u).or ((pr_run (leafTest pr_sorts) u).or
    (pr_run (leafTest pr_logic) u))
  have m := pr_prior e i b
  have mp := m.and (pr_prior e i (pr_imp b p))
  have a (t) := p.eq (pr_neg (pr_ex t x (pr_neg b)))
  have el (s t) := (pr_freeTest s x c).neg.and (p.eq (pr_imp (pr_ex t x b) c))
  have y := (pr_prior e i (pr_imp b c)).and ((el false 5).or (el true 6))
  exact (pr_syntax x p).and ((pr_syntax x b).and ((pr_syntax x c).and
    (l.or (mp.or ((m.and ((a 5).or (a 6))).or y)))))

theorem proj₁ (u : ℕ) : (M).left u = tag u := rfl
theorem proj₂ (u : ℕ) : (M).right u = val u := rfl

theorem stmt_std (h i : ℕ) : stmt M h i = formulaCode ((allRows h).getD i blank).1 := by
  rw [stmt,slot_std]
  generalize (allRows h).getD i blank = u
  rcases u with ⟨p,a⟩
  rw [proj₁,encode_prod_val,tag,Nat.unpair_pair]; rfl

theorem prior_std {h i : ℕ} {l : Rows} (t : allRows h = l) (e : i ≤ l.length) (b : Formula)
    (v : seen (l.take i).reverse b) : Prior M h i (formulaCode b) := by
  obtain ⟨r,m,rfl⟩ := List.mem_map.mp v
  obtain ⟨j,s,rfl⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp m)
  have a : j < i := by simpa only [List.length_take,min_eq_left e] using s
  refine ⟨j,a,?_⟩
  rw [stmt_std,t,List.getD_eq_getElem _ _ (a.trans_le e),List.getElem_take]

theorem imp_std (p q : Formula) : imp M (formulaCode p) (formulaCode q) =
    formulaCode (p.imp q) := rfl

theorem row_std {h i : ℕ} {l : Rows} (t : allRows h = l) (e : i ≤ l.length) (u : Line)
    (a : Step (seen (l.take i).reverse) u.2 u.1) : Row M h i (encode u) := by
  rcases u with ⟨p,x,y,b,c⟩
  have m := step_mono (prior_std t e) _ _ a
  have idf (r : Formula) : encode r = formulaCode r := rfl
  simp only [Row,proj₁,proj₂,encode_prod_val,encode_nat,idf,tag,val,Nat.unpair_pair]
  refine ⟨syntax_std x p,syntax_std x b,syntax_std x c,?_⟩
  rcases m with l|l|l|⟨t,v⟩|⟨t,rfl|rfl⟩|⟨t,⟨s,rfl⟩|⟨s,rfl⟩⟩
  · left; left; apply (run_std _ (encode (p,x,y,b,c))).mpr; simpa using l
  · left; right; left; apply (run_std _ (encode (p,x,y,b,c))).mpr; simpa using l
  · left; right; right; apply (run_std _ (encode (p,x,y,b,c))).mpr; simpa using l
  · exact .inr (.inl ⟨t,v⟩)
  · exact .inr (.inr (.inl ⟨t,.inl rfl⟩))
  · exact .inr (.inr (.inl ⟨t,.inr rfl⟩))
  · exact .inr (.inr (.inr ⟨t,.inl ⟨mt (free_std _ _ _).mp s,rfl⟩⟩))
  exact .inr (.inr (.inr ⟨t,.inr ⟨mt (free_std _ _ _).mp s,rfl⟩⟩))

theorem ordered {l : Rows} (c : Checked l) {i : ℕ} (e : i < l.reverse.length) :
    Step (seen (l.reverse.take i).reverse) (l.reverse.getD i blank).2
      (l.reverse.getD i blank).1 := by
  induction l with
  | nil => simp at e
  | cons r l ih =>
    rw [List.reverse_cons] at e ⊢
    by_cases b : i < l.reverse.length
    · rw [List.take_append_of_le_length b.le,List.getD_append _ _ _ _ b]
      exact ih c.2 b
    have j : i = l.reverse.length := by simp only [List.length_append,List.length_singleton] at e; omega
    rw [j,List.take_append_of_le_length le_rfl,List.take_length,List.reverse_reverse,
      List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    exact c.1

end
end R5UpperTranslation
