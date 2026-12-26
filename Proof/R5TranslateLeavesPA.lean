import R5TranslateLeavesTerms

/-! `UniformPR.paAt` 的原始两类式。下列项都在当前数域求值。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateLeaves
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperTranslation R5UpperKB.Machine
open Nat.Partrec (Code)
open T
noncomputable section
local notation "M" => RawModel.standardModel
namespace PAWord

def eqn (i j : T) := (lit 0).pair (i.pair j)
def rel (e : T) (i j : ℕ) := (lit 1).pair (e.pair ((lit i).pair (lit j)))
def run (e : T) := rel (idx e)
def neg (p : T) := (lit 3).pair p
def con (p q : T) := (lit 4).pair (p.pair q)
def ex (i : T) (p : T) := (lit 5).pair (i.pair p)
def arr (p q : T) := neg (con p (neg q))
def iff' (p q : T) := con (arr p q) (arr q p)
def all (i : ℕ) (p : T) := neg (ex (lit i) (neg p))
def tag (i : T) := neg (ex i (neg (eqn i i)))
def fixed (p : Fml) := lit (formulaCode (liftF p))
def call (c : T) (x y z : ℕ) := ex (lit 10) (con (fixed (RawSyntax.pair x y 10)) (run c 10 z))
def call₃ (c : T) (x y z v : ℕ) := ex (lit 9) (con (fixed (RawSyntax.pair y z 9)) (call c x 9 v))

def suffix := match RawSyntax.basic .zero with
  | .and _ (.and _ s) => s
  | p => p

def basic (c : T) :=
  con (all 0 (all 1 (all 2 (arr (run c 0 1) (arr (run c 0 2) (eqn (lit 1) (lit 2)))))))
    (con (all 0 (ex (lit 1) (run (plain c) 0 1))) (fixed suffix))

def test (c : T) := all 0 (all 1 (iff' (rel c 0 1)
  (ex (lit 2) (con (fixed (RawSyntax.run .zero 0 2))
    (ex (lit 3) (con (fixed (RawSyntax.run .succ 2 3)) (call c 0 1 3)))))))

def eval (c d : T) := con
  (all 0 (all 1 (iff' (run (pairC c d) 0 1)
    (ex (lit 2) (ex (lit 3) (con (run c 0 2) (con (run d 0 3) (fixed (RawSyntax.pair 2 3 1)))))))))
  (all 0 (all 1 (iff' (run (compC c d) 0 1) (ex (lit 2) (con (run d 0 2) (run c 2 1))))))

def recurse (c d : T) :=
  let h := precC c d
  let start := iff' (call h 0 2 1) (run c 0 1)
  let step := iff' (call h 0 3 2) (ex (lit 4) (con (call h 0 1 4) (call₃ d 0 1 4 2)))
  con (all 0 (all 1 (ex (lit 2) (con (fixed (RawSyntax.run .zero 0 2)) start))))
    (all 0 (all 1 (all 2 (ex (lit 3) (con (fixed (RawSyntax.run .succ 1 3)) step)))))

def search (c : T) :=
  let earlier := all 4 (arr (fixed (RawSyntax.lt 4 1).neg) (arr (fixed (RawSyntax.lt 4 2))
    (ex (lit 5) (con (call c 0 4 5) (fixed (Fml.eq 5 3).neg)))))
  let result := iff' (call (searchC c) 0 1 2)
    (con (fixed (RawSyntax.lt 2 1).neg) (con (call c 0 2 3) earlier))
  all 0 (all 1 (all 2 (ex (lit 3) (con (fixed (RawSyntax.run .zero 0 3)) result))))

def laws (c d : T) := con (basic c) (con (fixed RawSyntax.order) (con (fixed RawSyntax.coding)
    (con (test c) (con (eval c d) (con (recurse c d) (search c))))))

def sentence (c d : T) := con (tag (c.pair d)) (laws c d)

theorem pair_get (a b : T) (z : ℕ) : (a.pair b).get M z = Nat.pair (a.get M z) (b.get M z) := rfl
theorem lit_get (n z : ℕ) : (lit n).get M z = n := num_std n

theorem sentence_std (c d : T) (z : ℕ) : (sentence c d).get M z =
    formulaCode (RawSyntax.sentence (text (c.get M z)) (text (d.get M z))) := by
  simp only [sentence,laws,basic,test,eval,recurse,search,call₃,call,all,iff',arr,ex,con,eqn,
    neg,run,rel,tag,fixed,pair_get,lit_get,idx_std,pair_std,comp_std,prec_std,search_std,
    plain_std,text_index]
  conv_rhs => unfold RawSyntax.sentence; rw [index_text,index_text]
  simp only [RawSyntax.laws,RawSyntax.tag,RawSyntax.basic,RawSyntax.test,RawSyntax.eval,
    RawSyntax.recurse,RawSyntax.search,RawSyntax.call₃,RawSyntax.call,RawSyntax.run,RawSyntax.lt,
    RawSyntax.pair,suffix,Transfer.all',Transfer.arr,Transfer.iff',liftF,formulaCode,index_text]

def pa : Prog (fun x => formulaCode (paAt x)) := build paAt_pr

def splitAt (x : T) := (T.use pa x.s).eq (sentence x.l x.r)

theorem split_std (x : T) (z : ℕ) : (splitAt x).holds M z := by
  simp only [splitAt,T.eq,T.use,Prog.std,sentence_std]
  change formulaCode (paAt (x.get M z + 1)) = _
  rfl

open GapStudy.ThreeSort.Arithmetic R5UpperChecker

def liftP : Prog (fun x => formulaCode (liftFormula (R5UpperChecker.read x))) :=
  build (pr_code.comp (pr_lift.comp pr_read))

def lift (x : T) := T.use liftP x

def arithmetic : Test (fun z => (R5UpperChecker.read z).arith) :=
  R5UpperKB.Machine.test (pr_arith.comp pr_read)

def comp (x y b : T) :=
  let m := (lit 2).pair (x.pair y)
  (lit 6).pair (y.pair (neg (ex x (neg (con (arr m b) (arr b m))))))

theorem comp_std (x y b : T) (z : ℕ) (p : Formula) (e : b.get M z = formulaCode p) :
    (comp x y b).get M z = formulaCode (comprehension (x.get M z) (y.get M z) p) := by
  simp only [comp,neg,ex,con,arr,pair_get,lit_get,e]
  rfl

def ind := lit (formulaCode (liftFormula (inductionOn lessIndex)))

def casesAt (u : T) :=
  let p := u.l
  let x := u.r.l
  let y := u.r.r.l
  let b := u.r.r.r.l
  (p.eq (lift (T.use pa x))).or ((p.eq ind).or
    ((T.app arithmetic b).and ((T.app (freeTest true) (y.pair b)).neg.and
      (p.eq (lift (comp x y b))))))

def checkedAt (u : T) := ((T.app canon u.l).and (T.app canon u.r.r.r.l)).imp
  ((T.app (leafTest pr_number) u).iff (casesAt u))

theorem canonical (z : ℕ) (a : IsCode M z) : formulaCode (R5UpperChecker.read z) = z :=
  (run_std canon z).mp a

theorem checked_std (u : T) (z : ℕ) : (checkedAt u).holds M z := by
  let p := u.l.get M z
  let b := u.r.r.r.l.get M z
  let x := u.r.l.get M z
  let y := u.r.r.l.get M z
  rintro ⟨ap,ab⟩
  have h := canonical p ap
  have k := canonical b ab
  have eq := comp_std u.r.l u.r.r.l u.r.r.r.l z _ k.symm
  change Run M (leafTest pr_number) (u.get M z) ↔ _
  rw [run_std]
  change number (x,y,R5UpperChecker.read b,R5UpperChecker.read (u.r.r.r.r.get M z))
    (R5UpperChecker.read p) ↔ _
  have e (q : Formula) : R5UpperChecker.read p = q ↔ p = formulaCode q := by
    rw [← formulaCode_injective.eq_iff,h]
  have f : Run M (freeTest true) (Nat.pair y b) ↔ (R5UpperChecker.read b).free true y := by
    rw [run_std]; simp only [R5UpperChecker.tag,val,Nat.unpair_pair]
  simp only [casesAt,T.eq,B.or,B.and,B.neg,T.app,ind,lift,T.use,Prog.std,eq,read_code,lit_get,
    pair_get]
  rw [number]
  rw [e,e (inductionOn lessIndex |> liftFormula),e (liftFormula (comprehension x y (R5UpperChecker.read b)))]
  exact or_congr Iff.rfl (or_congr Iff.rfl (and_congr (run_std arithmetic b).symm
    (and_congr (not_congr f.symm) Iff.rfl)))

end PAWord
end
end R5TranslateLeaves
