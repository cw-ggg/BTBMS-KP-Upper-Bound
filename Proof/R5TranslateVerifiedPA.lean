import R5TranslateVerifiedTerm

/-! 对内部程序号展开原算术模式，并逐项检查 plain 的递归。 -/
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

namespace T

def run (c : T) (x y : ℕ) := rel (graph c) x y
def atPair (x y z : ℕ) := fixed (liftF (RawSyntax.pair x y z))
def call (c : T) (x y z : ℕ) := someN (lit 10) (conj (atPair x y 10) (run c 10 z))
def triple (c : T) (x y z v : ℕ) := someN (lit 9) (conj (atPair y z 9) (call c x 9 v))
def lt (x y : ℕ) := fixed (liftF (RawSyntax.lt x y))
def eq (x y : ℕ) := eqn (lit x) (lit y)
def all (x : ℕ) := allN (lit x)
def ex (x : ℕ) := someN (lit x)

def base (c : T) :=
  conj (all 0 (all 1 (all 2 (arr (run c 0 1) (arr (run c 0 2) (eq 1 2))))))
  (conj (all 0 (ex 1 (run c.plain 0 1)))
  (conj (all 0 (all 1 (all 2 (all 3 (arr (run (lit 0) 0 1) (arr (run (lit 0) 2 3) (eq 1 3)))))))
  (conj (all 0 (all 1 (ex 2 (atPair 0 1 2))))
    (all 0 (all 1 (all 2 (all 3 (arr (atPair 0 1 2) (arr (atPair 0 1 3) (eq 2 3))))))))))

def test (c : T) :=
  all 0 (all 1 (both (rel c 0 1)
    (ex 2 (conj (run (lit 0) 0 2) (ex 3 (conj (run (lit 1) 2 3) (call c 0 1 3)))))))

def combine (c d : T) :=
  conj (all 0 (all 1 (both (run (join c d) 0 1)
    (ex 2 (ex 3 (conj (run c 0 2) (conj (run d 0 3) (atPair 2 3 1))))))))
  (all 0 (all 1 (both (run (compose c d) 0 1)
    (ex 2 (conj (run d 0 2) (run c 2 1))))))

def recursion (c d : T) :=
  conj (all 0 (all 1 (ex 2 (conj (run (lit 0) 0 2)
    (both (call (recu c d) 0 2 1) (run c 0 1))))))
  (all 0 (all 1 (all 2 (ex 3 (conj (run (lit 1) 1 3)
    (both (call (recu c d) 0 3 2)
      (ex 4 (conj (call (recu c d) 0 1 4) (triple d 0 1 4 2)))))))))

def minimum (c : T) :=
  all 0 (all 1 (all 2 (ex 3 (conj (run (lit 0) 0 3)
    (both (call (search c) 0 1 2)
      (conj (nt (lt 2 1)) (conj (call c 0 2 3) (all 4
        (arr (nt (lt 4 1)) (arr (lt 4 2) (ex 5 (conj (call c 0 4 5) (nt (eq 5 3))))))))))))))

def sentence :=
  let c := arg.fst
  let d := arg.snd
  conj (allN arg (eqn arg arg)) (conj (base c) (conj (fixed (liftF RawSyntax.order))
    (conj (fixed (liftF RawSyntax.coding)) (conj (test c) (conj (combine c d)
    (conj (recursion c d) (minimum c)))))))

theorem sentence_std (z : ℕ) : eval M sentence z = formulaCode (rawAt z) := by
  simp only [sentence,base,test,combine,recursion,minimum,triple,call,atPair,lt,eq,all,ex,
    run,graph,join,compose,recu,search,plus4,allN,both,arr,conj,nt,someN,eqn,rel,eval,
    pair_std,num_std,succ_std,twice_std,fixed_std,Prog.std,proj₁,proj₂,tag,val]
  unfold rawAt RawSyntax.sentence RawSyntax.tag RawSyntax.laws RawSyntax.basic RawSyntax.test
    RawSyntax.eval RawSyntax.recurse RawSyntax.search RawSyntax.call₃ RawSyntax.call RawSyntax.run
    Transfer.iff' Transfer.arr Transfer.all'
  have ee (n : ℕ) : indexOf (ofNat Code n) = n := encode_ofNat _
  simp only [ee,Nat.pair_unpair]
  have ec (n : ℕ) : Code.encodeCode (ofNat Code n) = n := encode_ofNat (α:=Code) n
  simp only [liftF,formulaCode,Raw.runIndex,Raw.runCode,indexOf,Code.encodeCode_eq,Code.encodeCode,ec]
  simp only [Nat.pair_unpair,show ∀ n : ℕ, n+4 = n+1+1+1+1 from fun _ => rfl]

end T
end
end R5TranslateVerified
