import R5UpperTranslationFlat

/-! 有限模式的数码构造。程序文本使用与 Code 一致的四倍数编码。 -/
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

def twiceCode : Code := .prec .zero (.comp .succ (.comp .succ (.comp .right .right)))
theorem twice_ns : OneY.PairPTO.Calibration.NoSearch twiceCode :=
  ⟨trivial,trivial,trivial,trivial,trivial⟩
def twice (x : α) := (R.total twiceCode twice_ns (R.pair R.zero x)).choose

theorem twice_zero : twice R R.zero = R.zero := by
  have e := (R.total twiceCode twice_ns (R.pair R.zero R.zero)).choose_spec
  exact (R.zero_eq _ _).mp ((R.prec_zero _ _ _ _).mp e)

theorem twice_succ (x : α) : twice R (R.S x) = R.S (R.S (twice R x)) := by
  have e := (R.total twiceCode twice_ns (R.pair R.zero (R.S x))).choose_spec
  obtain ⟨u,v,w⟩ := (R.prec_succ _ _ _ _ _).mp e
  have k : u = twice R x := R.functional _ _ _ _ v (R.total _ twice_ns _).choose_spec
  rw [k] at w
  obtain ⟨a,b,c⟩ := (R.comp_eq _ _ _ _).mp w
  have y := (R.comp_eval (R.right_eval R.zero (R.pair x (twice R x)))).mpr (R.right_eval _ _)
  rw [(R.succ_eq _ _).mp ((R.comp_eval y).mp b)] at c
  exact (R.succ_eq _ _).mp c

theorem twice_std (x : ℕ) : twice M x = 2*x := by
  induction x with
  | zero => exact twice_zero M
  | succ x ih =>
    change twice M ((M).S x) = _
    rw [twice_succ,ih]; change 2*x+1+1 = _; omega

theorem pr_twice {f : Func} (h : PR f) : PR (fun r x => twice r (f r x)) :=
  (show PR (fun r x => (r.total twiceCode twice_ns x).choose) from
    ⟨_,twice_ns,fun r x => (r.total _ twice_ns x).choose_spec⟩).comp (PR.zero.pair h)

def plainProg : Prog (fun x => indexOf (RawSyntax.plain (ofNat Code x))) :=
  build (indexOf_pr.comp (RawSyntax.plain_pr.comp (Primrec.ofNat Code)))

inductive T where
  | arg
  | lit (n : ℕ)
  | fst (a : T)
  | snd (a : T)
  | pair (a b : T)
  | succ (a : T)
  | dbl (a : T)
  | plain (a : T)

namespace T

noncomputable def eval : T → α → α
  | arg, z => z
  | lit n, _ => num R n
  | fst t, z => R.left (eval t z)
  | snd t, z => R.right (eval t z)
  | pair a b, z => R.pair (eval a z) (eval b z)
  | succ a, z => R.S (eval a z)
  | dbl a, z => twice R (eval a z)
  | plain a, z => plainProg.val R (eval a z)

theorem pr (t : T) : PR (fun r z => eval r t z) := by
  induction t with
  | arg => exact PR.id
  | lit n => exact pr_num n
  | fst _ h => exact h.left
  | snd _ h => exact h.right
  | pair _ _ h k => exact h.pair k
  | succ _ h => exact h.succ
  | dbl _ h => exact pr_twice h
  | plain _ h => exact plainProg.pr.comp h

def eqn (x y : T) := pair (lit 0) (pair x y)
def rel (r : T) (x y : ℕ) := pair (lit 1) (pair r (pair (lit x) (lit y)))
def mem (x y : T) := pair (lit 2) (pair x y)
def nt (p : T) := pair (lit 3) p
def conj (p q : T) := pair (lit 4) (pair p q)
def someN (x : T) (p : T) := pair (lit 5) (pair x p)
def someS (x : T) (p : T) := pair (lit 6) (pair x p)
def arr (p q : T) := nt (conj p (nt q))
def both (p q : T) := conj (arr p q) (arr q p)
def allN (x p : T) := nt (someN x (nt p))
def allS (x p : T) := nt (someS x (nt p))

noncomputable def fixed : Formula → T
  | .eq x y => eqn (lit x) (lit y)
  | .rel i x y => rel (lit i) x y
  | .mem x y => mem (lit x) (lit y)
  | .neg p => nt (fixed p)
  | .and p q => conj (fixed p) (fixed q)
  | .ex x p => someN (lit x) (fixed p)
  | .exSet x p => someS (lit x) (fixed p)

theorem pair_std (x y : ℕ) : (M).pair x y = Nat.pair x y := rfl
theorem succ_std (x : ℕ) : (M).S x = x+1 := rfl

theorem fixed_std (p : Formula) (z : ℕ) : eval M (fixed p) z = formulaCode p := by
  induction p <;> simp only [fixed,eqn,rel,mem,nt,conj,someN,someS,eval,pair_std,num_std,formulaCode, *]

def plus4 (a : T) := a.succ.succ.succ.succ
def join (a b : T) := plus4 (pair a b).dbl.dbl
def compose (a b : T) := plus4 (pair a b).dbl.succ.dbl
def recu (a b : T) := plus4 (pair a b).dbl.dbl.succ
def search (a : T) := plus4 a.dbl.succ.dbl.succ
def graph (a : T) := compose (lit (indexOf Raw.equalCode)) (join (compose a (lit 2)) (lit 3))

end T

end
end R5TranslateVerified
