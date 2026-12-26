import R5TranslateVerifiedStandard

/-! 逐项核对自由槽、三类守卫与带标记的整棵公式。 -/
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

def initP : Prog (fun d => encode (empty d)) := build (Primrec.encode.comp
  ((Primrec.const ([],[])).pair (Primrec.id.pair (Primrec.const ([],[],[])))))

def guardP : Prog (fun z => formulaCode (Tagged.guards (Tagged.freeSlots (tag z)) (val z))) :=
  build (pr_code.comp (pr_guards.comp pr_tag pr_val))

def startAt (d : α) := initP.val R d
def ga (d i : α) := guardP.val R (R.pair d i)
def first (d i : α) := dst R false (startAt R d) i

def Guards (d w : α) := ga R d R.zero = Eqn R R.zero R.zero ∧
  ∀ i, i < w → let x := first R d i
    ga R d (R.S i) = Con R (ga R d i) (Con R (Rel R (num R 0) x x)
      (Con R (Rel R (num R 1) (R.S x) (R.S x)) (Rel R (num R 2) (R.S (R.S x)) (R.S (R.S x)))))

def Address (d n : α) := first R d R.zero = R.S (R.S d) ∧
  ∀ i, i < n → first R d (R.S i) = R.S (R.S (R.S (first R d i))) ∧
    dst R true (startAt R d) i = R.S (first R d i) ∧
    lev R false (startAt R d) i = i ∧ lev R true (startAt R d) i = i

theorem pr_guards' (d : PR f) (w : PR g) : PRPred (fun r z => Guards r (f r z) (g r z)) := by
  have a := d.comp PR.id.left
  have i := PR.id.right
  have x := (destP false).pr.comp ((initP.pr.comp a).pair i)
  have rel {k : Func} (j : ℕ) (v : PR k) := (pr_num 1).pair ((pr_num j).pair (v.pair v))
  have con {k m : Func} (p : PR k) (q : PR m) := (pr_num 4).pair (p.pair q)
  have t := con (rel 0 x) (con (rel 1 x.succ) (rel 2 x.succ.succ))
  have c := (guardP.pr.comp (a.pair i.succ)).eq (con (guardP.pr.comp (a.pair i)) t)
  have z := (guardP.pr.comp (d.pair PR.zero)).eq ((pr_num 0).pair (PR.zero.pair PR.zero))
  refine (z.and (c.allBound w)).of_iff ?_
  intro N l z W r j
  simp only [Guards,Eqn,Con,Rel,ga,first,dst,startAt,r.left_pair,r.right_pair]

theorem pr_address (d : PR f) (w : PR g) : PRPred (fun r z => Address r (f r z) (g r z)) := by
  have a := initP.pr.comp d
  have i := PR.id.right
  have e := a.comp PR.id.left
  have b := e.pair i
  have x := (destP false).pr.comp b
  have u := ((destP false).pr.comp (e.pair i.succ)).eq x.succ.succ.succ
  have v := ((destP true).pr.comp b).eq x.succ
  have m (s) := ((levelP s).pr.comp b).eq i
  have z := ((destP false).pr.comp (a.pair PR.zero)).eq d.succ.succ
  refine (z.and ((u.and (v.and ((m false).and (m true)))).allBound w)).of_iff ?_
  intro N l z W r j
  simp only [Address,first,dst,startAt,lev,r.left_pair,r.right_pair]

theorem start_std (d : ℕ) : startAt M d = encode (empty d) := initP.std d

theorem ga_std (d i : ℕ) : ga M d i = formulaCode (Tagged.guards (Tagged.freeSlots d) i) := by
  rw [ga,T.pair_std,Prog.std]; simp only [tag,val,Nat.unpair_pair]

theorem first_std (d i : ℕ) : first M d i = d+2+3*i := by
  rw [first,start_std,dst_std]; simp [dest,level,empty,idx,Tagged.freeSlots]

theorem guards_std (d w : ℕ) : Guards M d w := by
  constructor
  · rw [ga_std]; rfl
  intro i _
  simp only [first_std,ga_std,T.succ_std,Tagged.guards,Tagged.tag,Con,Rel,formulaCode,T.pair_std,
    num_std,Tagged.freeSlots]

theorem address_std (d n : ℕ) : Address M d n := by
  constructor
  · rw [first_std,T.succ_std,T.succ_std]; rfl
  intro i _
  simp only [first_std,T.succ_std,start_std,dst_std,lev_std]
  simp [dest,level,empty,idx,Tagged.freeSlots]; omega

def Forest (l n : α) := ∀ k, k < n → IsCode R k →
  ∀ e, e < l → cap R e k < l → Node R n l e k

theorem pr_forest (l : PR f) (n : PR g) : PRPred (fun r z => Forest r (f r z) (g r z)) := by
  have k := PR.id.left.right
  have e := PR.id.right
  have a := l.comp PR.id.left
  have b := a.comp PR.id.left
  have h := ((capP.pr.comp (e.pair k)).lt b).imp (pr_node (n.comp PR.id.left.left) b e k)
  refine (((pr_codeTest PR.id.right).imp (h.allBound a)).allBound n).of_iff ?_
  intro N l z W r j
  simp only [Forest,cap,r.left_pair,r.right_pair]

theorem forest_std (l n : ℕ) : Forest M l n := by
  intro k u a e _ t
  have hk : formulaCode (read k) = k := (run_std canon k).mp a
  have he := encode_ofNat (α:=Context) e
  rw [← hk,← he] at t ⊢
  rw [← hk] at u
  rw [cap_std] at t
  exact node_std n l _ _ u t

def Lift (p q : α) :=
  let n := R.S p
  let d := dep R p
  let e := startAt R d
  let l := R.S (cap R e p)
  let w := wid R e p
  Syntax R R.zero p ∧ Fits R l e p ∧ Forest R l n ∧ Address R d n ∧ Address R d w ∧
    Guards R d w ∧ q = imp R (ga R d w) (out R e p)

theorem pr_lift' (a : PR f) (b : PR g) : PRPred (fun r z => Lift r (f r z) (g r z)) := by
  have d := heightP.pr.comp a
  have e := initP.pr.comp d
  have u := e.pair a
  have l := (capP.pr.comp u).succ
  have w := widthP.pr.comp u
  have v := b.eq (R5UpperTranslation.pr_imp (guardP.pr.comp (d.pair w)) (bodyP.pr.comp u))
  exact (pr_syntax PR.zero a).and ((pr_fits l e a).and ((pr_forest l a.succ).and
    ((pr_address d a.succ).and ((pr_address d w).and ((pr_guards' d w).and v)))))

theorem lift_std (p : Formula) : Lift M (formulaCode p) (formulaCode (liftFormula p)) := by
  unfold Lift
  simp only [dep_std,start_std,wid_std,cap_std,fit_std,forest_std,address_std,guards_std,
    ga_std,out_std,T.succ_std,imp_std,true_and]
  refine ⟨syntax_std _ _,Nat.lt_succ_self _,?_⟩
  have h := depth_eq p id id
  have i : idx [] = id := rfl
  simp only [body,raw,empty,init_slots,i,liftFormula,Tagged.statement,Tagged.depth,Tagged.width,
    Tagged.code,h]

theorem Lift.root {p q : α} (h : Lift R p q) :
    Node R (R.S p) (R.S (cap R (startAt R (dep R p)) p)) (startAt R (dep R p)) p := by
  exact h.2.2.1 _ (by rw [R.s]; exact R.M.lt_next _) h.1.1 _ h.2.1.1 h.2.1.2

theorem Forest.child {l n e p b : α} (h : Forest R l n) (i : p < n) (c : Child R p b)
    (u : Fits R l e b) : Node R n l e b := h _ (c.1.trans i) c.2 _ u.1 u.2

end
end R5TranslateVerified
