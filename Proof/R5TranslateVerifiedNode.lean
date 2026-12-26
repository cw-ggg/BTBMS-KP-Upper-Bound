import R5TranslateVerifiedEnv

/-! 所有地址更新只检查根公式实际覆盖的变量范围。 -/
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
variable {f g j k m : Func}

def arithT : Test (fun z => (read z).arith) := test (pr_arith.comp pr_read)
def Ar (p : α) := Run R arithT p

theorem ar_std (p : Formula) : Ar M (formulaCode p) ↔ p.arith := by
  rw [Ar,run_std,read_code]

def Rel (a x y : α) := R.pair (num R 1) (R.pair a (R.pair x y))
def Con (x y : α) := R.pair (num R 4) (R.pair x y)
def Eqn (x y : α) := R.pair (num R 0) (R.pair x y)
def MaxEq (x y z : α) := (¬x < y ∧ z = x) ∨ (x < y ∧ z = y)

theorem maxEq_std (x y z : ℕ) : MaxEq x y z ↔ z = max x y := by unfold MaxEq; omega

theorem pr_max (a : PR f) (b : PR g) (c : PR j) :
    PRPred (fun r z => MaxEq (f r z) (g r z) (j r z)) :=
  ((a.lt b).neg.and (c.eq a)).or ((a.lt b).and (c.eq b))

def Update (s : Bool) (n e x v : α) :=
  let t := ext R s e x v
  ∀ i, i < n →
    (i = x → lev R s t i = R.zero ∧ dst R s t i = v) ∧
    (¬i = x → lev R s t i = R.S (lev R s e i) ∧ dst R s t i = dst R s e i) ∧
    lev R (!s) t i = lev R (!s) e i ∧ dst R (!s) t i = dst R (!s) e i

theorem pr_update (s : Bool) (a : PR f) (b : PR g) (c : PR j) (d : PR k) :
    PRPred (fun r z => Update r s (f r z) (g r z) (j r z) (k r z)) := by
  have e := b.comp PR.id.left
  have t := ((extendP s).pr.comp (b.pair (c.pair d))).comp PR.id.left
  have y := t.pair PR.id.right
  have u := e.pair PR.id.right
  have l := (levelP s).pr.comp y
  have r := (destP s).pr.comp y
  have q := PR.id.right.eq (c.comp PR.id.left)
  have h := q.imp ((l.eq PR.zero).and (r.eq (d.comp PR.id.left)))
  have w := q.neg.imp ((l.eq ((levelP s).pr.comp u).succ).and (r.eq ((destP s).pr.comp u)))
  have h₁ := ((levelP (!s)).pr.comp y).eq ((levelP (!s)).pr.comp u)
  have h₂ := ((destP (!s)).pr.comp y).eq ((destP (!s)).pr.comp u)
  refine ((h.and (w.and (h₁.and h₂))).allBound a).of_iff ?_
  intro N l z W r i
  simp only [Update,lev,dst,ext,r.left_pair,r.right_pair]

theorem update_std (s : Bool) (n : ℕ) (e : Context) (x v : ℕ) : Update M s n (encode e) x v := by
  intro i _
  simp only [ext_std,lev_std,dst_std,T.succ_std,show (M).zero = 0 from rfl]
  cases s <;> by_cases h : i=x <;> simp [dest,level,bind,idx_cons,shift,h,Function.update,
    show ∀ s i, slots (push s 0 i) = (slots s).push .num i from fun s i => push_slots s .num i,
    show ∀ s i, slots (push s 1 i) = (slots s).push .real i from fun s i => push_slots s .real i,
    Tagged.Slots.push,cons]

def Fits (l e p : α) := e < l ∧ cap R e p < l

theorem pr_fits (a : PR f) (b : PR g) (c : PR j) :
    PRPred (fun r z => Fits r (f r z) (g r z) (j r z)) :=
  (b.lt a).and ((capP.pr.comp (b.pair c)).lt a)

def Quant (s : Bool) (n l e p x b : α) :=
  let v := R.S (R.S (dep R b))
  let t := ext R s e x v
  dep R p = R.S (dep R b) ∧ Update R s n e x v ∧ Fits R l t b ∧
    wid R e p = wid R t b ∧
    out R e p = neg R (gen R 5 v (imp R (Rel R (num R (if s then 1 else 0)) v v)
      (neg R (out R t b))))

theorem pr_quant {u : Func} (s : Bool) (a : PR f) (b : PR g) (c : PR j) (d : PR k)
    (i : PR m) (q : PR u) :
    PRPred (fun r z => Quant r s (f r z) (g r z) (j r z) (k r z) (m r z) (u r z)) := by
  have h := heightP.pr.comp q
  have v := h.succ.succ
  have t := (extendP s).pr.comp (c.pair (i.pair v))
  have rel := (pr_num 1).pair ((pr_num (if s then 1 else 0)).pair (v.pair v))
  have u := bodyP.pr.comp (t.pair q)
  have x := R5UpperTranslation.pr_imp rel (R5UpperTranslation.pr_neg u)
  have y := R5UpperTranslation.pr_ex 5 v (R5UpperTranslation.pr_neg x)
  have w := (widthP.pr.comp (c.pair d)).eq (widthP.pr.comp (t.pair q))
  have r := (bodyP.pr.comp (c.pair d)).eq (R5UpperTranslation.pr_neg (R5UpperTranslation.pr_neg y))
  exact ((heightP.pr.comp d).eq h.succ).and ((pr_update s a c i v).and ((pr_fits b t q).and (w.and r)))

def Node (n l e p : α) :=
  let t := R.left p
  let u := R.right p
  let x := R.left u
  let b := R.right u
  let y := R.left b
  let z := R.right b
  let w := wid R e p
  let o := out R e p
  let d := dep R p
  let ar := Ar R p
  (t = num R 0 ∧ ar ∧ d = R.zero ∧ x < n ∧ b < n ∧
    MaxEq (R.S (lev R false e x)) (R.S (lev R false e b)) w ∧
    o = Eqn R (dst R false e x) (dst R false e b)) ∨
  (t = num R 1 ∧ ar ∧ d = R.zero ∧ y < n ∧ z < n ∧
    MaxEq (R.S (lev R false e y)) (R.S (lev R false e z)) w ∧
    o = Rel R (R.S (R.S (R.S (R.S (R.S x))))) (dst R false e y) (dst R false e z)) ∨
  (t = num R 2 ∧ ar ∧ d = R.zero ∧ x < n ∧ b < n ∧
    MaxEq (R.S (lev R false e x)) (R.S (lev R true e b)) w ∧
    o = Rel R (num R 3) (dst R false e x) (dst R true e b)) ∨
  (t = num R 3 ∧ (ar ↔ Ar R u) ∧ Fits R l e u ∧ d = dep R u ∧
    w = wid R e u ∧ o = neg R (out R e u)) ∨
  (t = num R 4 ∧ (ar ↔ Ar R x ∧ Ar R b) ∧ Fits R l e x ∧ Fits R l e b ∧
    MaxEq (dep R x) (dep R b) d ∧ MaxEq (wid R e x) (wid R e b) w ∧
    o = Con R (out R e x) (out R e b)) ∨
  (t = num R 5 ∧ (ar ↔ Ar R b) ∧ x < n ∧ Quant R false n l e p x b) ∨
  (t = num R 6 ∧ ¬ar ∧ x < n ∧ Quant R true n l e p x b)

theorem pr_node (n : PR f) (l : PR g) (e : PR j) (p : PR k) :
    PRPred (fun r z => Node r (f r z) (g r z) (j r z) (k r z)) := by
  have u := p.right
  have x := u.left
  have b := u.right
  have y := b.left
  have z := b.right
  have w := widthP.pr.comp (e.pair p)
  have o := bodyP.pr.comp (e.pair p)
  have d := heightP.pr.comp p
  have ar := pr_run arithT p
  have tag (i) := p.left.eq (pr_num i)
  have atom {a c : Func} (i : ℕ) (s : Bool) (h : PR a) (q : PR c) {P : Raw.Pred} (last : PRPred P) :=
    (tag i).and (ar.and ((d.eq PR.zero).and ((h.lt n).and ((q.lt n).and
    ((pr_max ((levelP false).pr.comp (e.pair h)).succ ((levelP s).pr.comp (e.pair q)).succ w).and last)))))
  have dn {a : Func} (h : PR a) := (destP false).pr.comp (e.pair h)
  have eq := o.eq ((pr_num 0).pair ((dn x).pair (dn b)))
  have rel := o.eq ((pr_num 1).pair (x.succ.succ.succ.succ.succ.pair ((dn y).pair (dn z))))
  have mem := o.eq ((pr_num 1).pair ((pr_num 3).pair ((dn x).pair ((destP true).pr.comp (e.pair b)))))
  have ou {a : Func} (h : PR a) := bodyP.pr.comp (e.pair h)
  have neg := (tag 3).and ((ar.iff (pr_run arithT u)).and ((pr_fits l e u).and
    ((d.eq (heightP.pr.comp u)).and ((w.eq (widthP.pr.comp (e.pair u))).and
      (o.eq (R5UpperTranslation.pr_neg (ou u)))))))
  have co := o.eq ((pr_num 4).pair ((ou x).pair (ou b)))
  have cm := pr_max (widthP.pr.comp (e.pair x)) (widthP.pr.comp (e.pair b)) w
  have cd := pr_max (heightP.pr.comp x) (heightP.pr.comp b) d
  have con := (tag 4).and ((ar.iff ((pr_run arithT x).and (pr_run arithT b))).and
    ((pr_fits l e x).and ((pr_fits l e b).and (cd.and (cm.and co)))))
  have en := (tag 5).and ((ar.iff (pr_run arithT b)).and ((x.lt n).and (pr_quant false n l e p x b)))
  have es := (tag 6).and (ar.neg.and ((x.lt n).and (pr_quant true n l e p x b)))
  exact (atom 0 false x b eq).or ((atom 1 false y z rel).or
    ((atom 2 true x b mem).or (neg.or (con.or (en.or es)))))

end
end R5TranslateVerified
