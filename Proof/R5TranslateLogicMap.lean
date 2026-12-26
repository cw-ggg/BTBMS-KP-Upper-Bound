import R5TranslateLogicTable

/-! 改名递归的检查范围。右式和两张改名表用一个内部数编码。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5TranslateLogic
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperChecker R5UpperKB.Machine
open R5UpperTranslation Encodable Denumerable Function
open Raw (PR PRPred Func)
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
local notation "M" => RawModel.standardModel
variable {f g k a b : Func}

def unpack (e : ℕ) : Ctx := (ofNat MapN (tag e),ofNat MapN (tag (val e)),read (val (val e)))

theorem pr_unpack : Primrec unpack :=
  ((Primrec.ofNat MapN).comp pr_tag).pair (((Primrec.ofNat MapN).comp (pr_tag.comp pr_val)).pair
    (pr_read.comp (pr_val.comp pr_val)))

def pushCtx (s : Bool) (f g : MapN) (x y : ℕ) (q : Formula) : Ctx :=
  if s then (f,(x,y)::g,q) else ((x,y)::f,g,q)

noncomputable def high : Formula → Ctx → ℕ
  | .neg p,(f,g,q) => max (encode (f,g,q)) (high p (f,g,inside q))
  | .and p t,(f,g,q) => max (encode (f,g,q)) (max (high p (f,g,left q)) (high t (f,g,right q)))
  | .ex x p,(f,g,q) => max (encode (f,g,q)) (high p (pushCtx false f g x (fst q) (right q)))
  | .exSet x p,(f,g,q) => max (encode (f,g,q)) (high p (pushCtx true f g x (fst q) (right q)))
  | _,e => encode e

theorem pr_high : Primrec (fun z : Ctx × Formula => high z.2 z.1) := by
  apply fold _ under (fun z => max (encode z.1.1) (max (z.2.getD 0 0) (z.2.getD 1 0))) pr_under
  · exact Primrec.nat_max.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.nat_max.comp (pr_get 0 Primrec.snd (Primrec.const 0)) (pr_get 0 Primrec.snd (Primrec.const 1)))
  rintro ⟨f,g,q⟩ p
  cases p <;> simp [calls,under,op,left,right,inside,fst,snd,arg,formulaCode,tag,val,read_code,high,pushCtx]

theorem le_high (p : Formula) (e : Ctx) : encode e ≤ high p e := by
  rcases e with ⟨f,g,q⟩
  cases p <;> simp [high]

def highP : Prog (fun z => high (read (val z)) (unpack (tag z))) :=
  build (pr_high.comp ((pr_unpack.comp pr_tag).pair (pr_read.comp pr_val)))

def renameT : Test (fun z => Formula.Ren (sub (unpack (tag z)).1) (sub (unpack (tag z)).2.1)
    (read (val z)) (unpack (tag z)).2.2) :=
  test (pr_ren.comp ((pr_unpack.comp pr_tag).pair (pr_read.comp pr_val)))

def lookupP (s : Bool) : Prog (fun z => sub (if s then (unpack (tag z)).2.1 else
    (unpack (tag z)).1) (val z)) := by
  apply build
  cases s
  · exact pr_sub.comp (Primrec.fst.comp (pr_unpack.comp pr_tag)) pr_val
  exact pr_sub.comp (Primrec.fst.comp (Primrec.snd.comp (pr_unpack.comp pr_tag))) pr_val

def target (e : α) := R.right (R.right e)
def cap (e p : α) := highP.val R (R.pair e p)
def lookup (s : Bool) (e i : α) := (lookupP s).val R (R.pair e i)

def Live (l e p : α) := e < l ∧ cap R e p < l ∧ IsCode R (target R e) ∧ Run R renameT (R.pair e p)

def Use (s : Bool) (e p i j : α) := i < R.S p ∧ Free R s i p ∧ lookup R s e i = j

def Carry (s : Bool) (e p u k : α) := ∀ i, i < R.S k → Free R s i k →
    Use R s e p i (lookup R s u i)

def Cross (s : Bool) (e p u k x y : α) := ∀ i, i < R.S k → Free R s i k →
    (i=x ∧ lookup R s u i=y) ∨ (i≠x ∧ lookup R s u i≠y ∧ Use R s e p i (lookup R s u i))

def Down (l e p k v : α) := ∃ u, u < l ∧ Live R l u k ∧ target R u = v ∧
    Carry R false e p u k ∧ Carry R true e p u k

def Bind (s : Bool) (l e p : α) :=
  let q := target R e
  let k := R.right (R.right p)
  let x := R.left (R.right p)
  let y := R.left (R.right q)
  ∃ u, u < l ∧ Live R l u k ∧ target R u = R.right (R.right q) ∧
    Carry R (!s) e p u k ∧ Cross R s e p u k x y

def Step (l e p : α) :=
  let q := target R e
  let t := R.left p
  let x := R.left (R.right p)
  let y := R.right (R.right p)
  let a := R.left (R.right q)
  let b := R.right (R.right q)
  t = R.left q ∧
    ((t = num R 0 ∧ Use R false e p x a ∧ Use R false e p y b) ∨
     (t = num R 1 ∧ x = a ∧ Use R false e p (R.left y) (R.left b) ∧
       Use R false e p (R.right y) (R.right b)) ∨
     (t = num R 2 ∧ Use R false e p x a ∧ Use R true e p y b) ∨
     (t = num R 3 ∧ Down R l e p (R.right p) (R.right q)) ∨
     (t = num R 4 ∧ Down R l e p x a ∧ Down R l e p y b) ∨
     (t = num R 5 ∧ Bind R false l e p) ∨ (t = num R 6 ∧ Bind R true l e p))

def Forest (l n : α) := ∀ p, p < n → IsCode R p → ∀ e, e < l → Live R l e p → Step R l e p

def Root (s : Bool) (x y e p : α) := ∀ i, i < R.S p →
  ((i=x ∧ lookup R s e i=y) ∨ (i≠x ∧ lookup R s e i=i)) ∧ lookup R (!s) e i=i

def init (s : Bool) (x y q : α) :=
  let t := R.S (R.pair (R.pair x y) R.zero)
  if s then R.pair R.zero (R.pair t q) else R.pair t (R.pair R.zero q)

def Rename (s : Bool) (x y p q : α) :=
  let e := init R s x y q
  let l := R.S (cap R e p)
  Live R l e p ∧ Forest R l (R.S p) ∧ Root R s x y e p

theorem pr_live (u : PR f) (v : PR g) (w : PR k) :
    PRPred (fun r z => Live r (f r z) (g r z) (k r z)) :=
  (v.lt u).and (((highP.pr.comp (v.pair w)).lt u).and ((pr_codeTest v.right.right).and
    (pr_run renameT (v.pair w))))

theorem pr_use (s : Bool) (u : PR f) (v : PR g) (w : PR k) (t : PR a) :
    PRPred (fun r z => Use r s (f r z) (g r z) (k r z) (a r z)) :=
  (w.lt v.succ).and ((pr_freeTest s w v).and (((lookupP s).pr.comp (u.pair w)).eq t))

theorem pr_carry (s : Bool) (u : PR f) (v : PR g) (w : PR k) (t : PR a) :
    PRPred (fun r z => Carry r s (f r z) (g r z) (k r z) (a r z)) := by
  have i := PR.id.right
  have x := (lookupP s).pr.comp ((w.comp PR.id.left).pair i)
  have m := pr_use s (u.comp PR.id.left) (v.comp PR.id.left) i x
  refine (((pr_freeTest s i (t.comp PR.id.left)).imp m).allBound t.succ).of_iff ?_
  intro N l z W r j; simp only [Carry,lookup,r.left_pair,r.right_pair]

theorem pr_cross {c : Func} (s : Bool) (u : PR f) (v : PR g) (w : PR k) (t : PR a) (x : PR b) (y : PR c) :
    PRPred (fun r z => Cross r s (f r z) (g r z) (k r z) (a r z) (b r z) (c r z)) := by
  have i := PR.id.right
  have j := (lookupP s).pr.comp ((w.comp PR.id.left).pair i)
  have m := pr_use s (u.comp PR.id.left) (v.comp PR.id.left) i j
  have p := i.eq (x.comp PR.id.left)
  have q := j.eq (y.comp PR.id.left)
  have e := (p.and q).or (p.neg.and (q.neg.and m))
  refine (((pr_freeTest s i (t.comp PR.id.left)).imp e).allBound t.succ).of_iff ?_
  intro N l z W r j; simp only [Cross,lookup,r.left_pair,r.right_pair,ne_eq]

theorem pr_down (l : PR f) (e : PR g) (p : PR k) (j : PR a) (v : PR b) :
    PRPred (fun r z => Down r (f r z) (g r z) (k r z) (a r z) (b r z)) := by
  have u := PR.id.right
  have i := PR.id.left
  have c (s) := pr_carry s (e.comp i) (p.comp i) u (j.comp i)
  have d := (pr_live (l.comp i) u (j.comp i)).and
    ((u.right.right.eq (v.comp i)).and ((c false).and (c true)))
  refine (d.exBound l).of_iff ?_
  intro N l z W r j; simp only [Down,target,r.left_pair,r.right_pair]

theorem pr_bind (s : Bool) (l : PR f) (e : PR g) (p : PR k) :
    PRPred (fun r z => Bind r s (f r z) (g r z) (k r z)) := by
  have u := PR.id.right
  have i := PR.id.left
  have a := p.comp i
  have b := e.comp i
  have q := b.right.right
  have c := pr_carry (!s) b a u a.right.right
  have j := pr_cross s b a u a.right.right a.right.left q.right.left
  have d := (pr_live (l.comp i) u a.right.right).and
    ((u.right.right.eq q.right.right).and (c.and j))
  refine (d.exBound l).of_iff ?_
  intro N l z W r j; simp only [Bind,target,r.left_pair,r.right_pair]

theorem pr_step (l : PR f) (e : PR g) (p : PR k) :
    PRPred (fun r z => Step r (f r z) (g r z) (k r z)) := by
  have q := e.right.right
  have x := p.right.left
  have y := p.right.right
  have a := q.right.left
  have b := q.right.right
  have t (j) := p.left.eq (pr_num j)
  have atom (s) := (pr_use false e p x a).and (pr_use s e p y b)
  have rel := (x.eq a).and ((pr_use false e p y.left b.left).and (pr_use false e p y.right b.right))
  have neg := pr_down l e p p.right q.right
  have both := (pr_down l e p x a).and (pr_down l e p y b)
  have quant := ((t 5).and (pr_bind false l e p)).or ((t 6).and (pr_bind true l e p))
  exact (p.left.eq q.left).and (((t 0).and (atom false)).or (((t 1).and rel).or
    (((t 2).and (atom true)).or (((t 3).and neg).or (((t 4).and both).or quant)))))

theorem pr_forest (l : PR f) (n : PR g) :
    PRPred (fun r z => Forest r (f r z) (g r z)) := by
  have p := PR.id.left.right
  have u := l.comp PR.id.left.left
  have e := PR.id.right
  have a := (pr_live u e p).imp (pr_step u e p)
  refine (((pr_codeTest e).imp (a.allBound (l.comp PR.id.left))).allBound n).of_iff ?_
  intro N l z W r j; simp only [Forest,r.left_pair,r.right_pair]

theorem pr_root (s : Bool) (x : PR f) (y : PR g) (e : PR k) (p : PR a) :
    PRPred (fun r z => Root r s (f r z) (g r z) (k r z) (a r z)) := by
  have i := PR.id.right
  have j (b) := (lookupP b).pr.comp ((e.comp PR.id.left).pair i)
  have c := i.eq (x.comp PR.id.left)
  have m := (c.and ((j s).eq (y.comp PR.id.left))).or (c.neg.and ((j s).eq i))
  refine ((m.and ((j (!s)).eq i)).allBound p.succ).of_iff ?_
  intro N l z W r j; simp only [Root,lookup,r.left_pair,r.right_pair,ne_eq]

theorem pr_rename (s : Bool) (x : PR f) (y : PR g) (p : PR k) (q : PR a) :
    PRPred (fun r z => Rename r s (f r z) (g r z) (k r z) (a r z)) := by
  have e : PR (fun r z => init r s (f r z) (g r z) (a r z)) := by
    have t := ((x.pair y).pair PR.zero).succ
    cases s
    · exact t.pair (PR.zero.pair q)
    exact PR.zero.pair (t.pair q)
  have l := (highP.pr.comp (e.pair p)).succ
  exact (pr_live l e p).and ((pr_forest l p.succ).and (pr_root s x y e p))

end
end R5TranslateLogic
