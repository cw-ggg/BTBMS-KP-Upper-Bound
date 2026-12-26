import R5TranslateNumberBase
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5TranslateNumber
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5TranslateVerified
open R5TranslateEnd (mark digits)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
  [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
  {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
open OneY.PairPTO.ACA.Second
open R5TranslatePool (Diagram AtomRule)
open R5UpperChecker (checker)
open R5TranslateRows (Decoder)

namespace Form

def run (c : T) (x y : ℕ) := rel (T.graph c) x y
def atPair (x y z : ℕ) := fixed (liftF (RawSyntax.pair x y z))
def call (c : T) (x y z : ℕ) := some 10 (con (atPair x y 10) (run c 10 z))
def triple (c : T) (x y z v : ℕ) := some 9 (con (atPair y z 9) (call c x 9 v))
def lt (x y : ℕ) := fixed (liftF (RawSyntax.lt x y))
def eq (x y : ℕ) := eqn (.lit x) (.lit y)
def base (c : T) :=
  con (all 0 (all 1 (all 2 (arr (run c 0 1) (arr (run c 0 2) (eq 1 2))))))
  (con (all 0 (some 1 (run c.plain 0 1)))
  (con (all 0 (all 1 (all 2 (all 3 (arr (run (.lit 0) 0 1) (arr (run (.lit 0) 2 3) (eq 1 3)))))))
  (con (all 0 (all 1 (some 2 (atPair 0 1 2))))
    (all 0 (all 1 (all 2 (all 3 (arr (atPair 0 1 2) (arr (atPair 0 1 3) (eq 2 3))))))))))

def test (c : T) :=
  all 0 (all 1 (iff' (rel c 0 1)
    (some 2 (con (run (.lit 0) 0 2) (some 3 (con (run (.lit 1) 2 3) (call c 0 1 3)))))))

def combine (c d : T) :=
  con (all 0 (all 1 (iff' (run (T.join c d) 0 1)
    (some 2 (some 3 (con (run c 0 2) (con (run d 0 3) (atPair 2 3 1))))))))
  (all 0 (all 1 (iff' (run (T.compose c d) 0 1)
    (some 2 (con (run d 0 2) (run c 2 1))))))

def recursion (c d : T) :=
  con (all 0 (all 1 (some 2 (con (run (.lit 0) 0 2)
    (iff' (call (T.recu c d) 0 2 1) (run c 0 1))))))
  (all 0 (all 1 (all 2 (some 3 (con (run (.lit 1) 1 3)
    (iff' (call (T.recu c d) 0 3 2)
      (some 4 (con (call (T.recu c d) 0 1 4) (triple d 0 1 4 2)))))))))

def minimum (c : T) :=
  all 0 (all 1 (all 2 (some 3 (con (run (.lit 0) 0 3)
    (iff' (call (T.search c) 0 1 2)
      (con (nt (lt 2 1)) (con (call c 0 2 3) (all 4
        (arr (nt (lt 4 1)) (arr (lt 4 2) (some 5 (con (call c 0 4 5) (nt (eq 5 3))))))))))))))

def sentence :=
  let c := T.arg.fst
  let d := T.arg.snd
  con (every false T.arg (eqn T.arg T.arg)) (con (base c) (con (fixed (liftF RawSyntax.order))
    (con (fixed (liftF RawSyntax.coding)) (con (test c) (con (combine c d)
    (con (recursion c d) (minimum c)))))))


theorem sentence_code : sentence.code = T.sentence := by
  simp only [sentence,base,test,combine,recursion,minimum,all,some,every,iff',arr,eq,run,
    atPair,call,triple,lt,code,fixed_code]
  rfl

end Form

variable (P : Machine.Parts checker)

/-- 各个代码等式用加强头本身的逐项编码。 -/
def graph (c x y : N L) := R5TranslateImp.runs (Fuel P) ((T.graph T.arg).eval R c) x y

def join (c d : N L) := (T.join T.arg.fst T.arg.snd).eval R (R.pair c d)
def comp (c d : N L) := (T.compose T.arg.fst T.arg.snd).eval R (R.pair c d)
def recu (c d : N L) := (T.recu T.arg.fst T.arg.snd).eval R (R.pair c d)
def search (c : N L) := (T.search T.arg).eval R c

theorem eval_graph (a : T) (z : N L) :
    (T.graph a).eval R z = (T.graph T.arg).eval R (a.eval R z) := rfl

theorem eval_join (a b : T) (z : N L) : (T.join a b).eval R z = join R (a.eval R z) (b.eval R z) := by
  simp only [join,T.join,T.plus4,T.eval,R.left_pair,R.right_pair]

theorem eval_comp (a b : T) (z : N L) : (T.compose a b).eval R z = comp R (a.eval R z) (b.eval R z) := by
  simp only [comp,T.compose,T.plus4,T.eval,R.left_pair,R.right_pair]

theorem eval_recu (a b : T) (z : N L) : (T.recu a b).eval R z = recu R (a.eval R z) (b.eval R z) := by
  simp only [recu,T.recu,T.plus4,T.eval,R.left_pair,R.right_pair]

theorem eval_search (a : T) (z : N L) : (T.search a).eval R z = search R (a.eval R z) := rfl

def Agrees (k : ℕ) := R5TranslateImp.runs (Fuel P) (num R k) = E L k

structure Core : Prop where
  left : Agrees R P Raw.fstIndex
  right : Agrees R P Raw.sndIndex
  zero : ∀ x y, graph R P (num R 0) x y ↔ y=R.zero
  succ : ∀ x y, graph R P (num R 1) x y ↔ y=R.S x
  less : Agrees R P lessIndex

structure Laws (c d : N L) : Prop where
  unique : ∀ x y u, graph R P c x y → graph R P c x u → y=u
  total : ∀ x, ∃ y, graph R P (plainProg.val R c) x y
  test : ∀ x y, R5TranslateImp.runs (Fuel P) c x y ↔ graph R P c (R.pair x y) R.one
  pair : ∀ x y, graph R P (join R c d) x y ↔ ∃ u v,
    graph R P c x u ∧ graph R P d x v ∧ y = R.pair u v
  compose : ∀ x y, graph R P (comp R c d) x y ↔ ∃ u, graph R P d x u ∧ graph R P c u y
  start : ∀ x y, graph R P (recu R c d) (R.pair x R.zero) y ↔ graph R P c x y
  step : ∀ x i y, graph R P (recu R c d) (R.pair x (R.S i)) y ↔ ∃ v,
    graph R P (recu R c d) (R.pair x i) v ∧ graph R P d (R.pair x (R.pair i v)) y
  minimum : ∀ x i y, graph R P (search R c) (R.pair x i) y ↔
    ¬ y < i ∧ graph R P c (R.pair x y) R.zero ∧
      ∀ j, ¬ j < i → j < y → ∃ v, graph R P c (R.pair x j) v ∧ v ≠ R.zero

variable {R P}

theorem Core.pair (a : Core R P) (x y z : N L) :
    (R5TranslateImp.runs (Fuel P) (num R Raw.fstIndex) z x ∧
     R5TranslateImp.runs (Fuel P) (num R Raw.sndIndex) z y) ↔ z = R.pair x y := by
  have left := a.left
  have right := a.right
  unfold Agrees at left right
  rw [left,right,R.fst_graph,R.snd_graph]
  constructor
  · rintro ⟨rfl,rfl⟩; exact (R.pair_unpair _).symm
  rintro rfl; rw [R.left_pair,R.right_pair]; exact ⟨rfl,rfl⟩

end
end R5TranslateNumber
