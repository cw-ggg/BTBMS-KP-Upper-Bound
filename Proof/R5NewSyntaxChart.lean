import R5NewSyntaxCore
import R5NewStationBase

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600
namespace R5NewSyntax
open GapStudy.ThreeSort GapStudy.Refutation R5NewStation

def lowCode : Low → ℕ
  | .eq i j => Nat.pair 0 (Nat.pair i j)
  | .rel k i j => Nat.pair 1 (Nat.pair k (Nat.pair i j))
  | .mem i j => Nat.pair 2 (Nat.pair i j)
  | .elem i j => Nat.pair 3 (Nat.pair i j)
  | .neg p => Nat.pair 4 (lowCode p)
  | .and p q => Nat.pair 5 (Nat.pair (lowCode p) (lowCode q))
  | .all .num p => Nat.pair 6 (lowCode p)
  | .all .real p => Nat.pair 7 (lowCode p)
def gateCode : Gate → ℕ
  | .eq i j => Nat.pair 0 (Nat.pair i j)
  | .rel k i j => Nat.pair 1 (Nat.pair k (Nat.pair i j))
  | .mem i j => Nat.pair 2 (Nat.pair i j)
  | .elem i j => Nat.pair 3 (Nat.pair i j)
  | .nand p q => Nat.pair 4 (Nat.pair (gateCode p) (gateCode q))
  | .bar .num p => Nat.pair 5 (gateCode p)
  | .bar .real p => Nat.pair 6 (gateCode p)

inductive Fn where
  | zero
  | succ
  | unit
  | comp
  | mapR
  | mapF
  | mapA
  | mapT
  | readN (i : ℕ)
  | readR (i : ℕ)
  | readF (i : ℕ)
  | number
  | real
  | fam
  | flag

def Fn.code : Fn → ℕ
  | .zero => Nat.pair 0 0
  | .succ => Nat.pair 1 0
  | .unit => Nat.pair 2 0
  | .comp => Nat.pair 3 0
  | .mapR => Nat.pair 4 0
  | .mapF => Nat.pair 5 0
  | .mapA => Nat.pair 6 0
  | .mapT => Nat.pair 7 0
  | .readN i => Nat.pair 8 i
  | .readR i => Nat.pair 9 i
  | .readF i => Nat.pair 10 i
  | .number => Nat.pair 11 0
  | .real => Nat.pair 12 0
  | .fam => Nat.pair 13 0
  | .flag => Nat.pair 14 0

inductive Pr where
  | isW
  | isN
  | isH
  | isR
  | isF
  | isA
  | isT
  | rel (i : ℕ)
  | chi
  | pay (i : ℕ)
  | mem
  | elem
  | mark (i : ℕ)
  | vote (p : Gate)
  | authN (l : Low)
  | authR (k : ℕ) (l : Low)

def Pr.code : Pr → ℕ
  | .isW => Nat.pair 0 0
  | .isN => Nat.pair 1 0
  | .isH => Nat.pair 2 0
  | .isR => Nat.pair 3 0
  | .isF => Nat.pair 4 0
  | .isA => Nat.pair 5 0
  | .isT => Nat.pair 6 0
  | .rel i => Nat.pair 7 i
  | .chi => Nat.pair 8 0
  | .pay i => Nat.pair 9 i
  | .mem => Nat.pair 10 0
  | .elem => Nat.pair 11 0
  | .mark i => Nat.pair 12 i
  | .vote p => Nat.pair 13 (gateCode p)
  | .authN l => Nat.pair 14 (lowCode l)
  | .authR k l => Nat.pair 15 (Nat.pair k (lowCode l))

def Model.op (M : Model) (f : Fn) := M.fn f.code
def Model.test (M : Model) (p : Pr) := M.pred p.code

structure Chart (M : Model) (D : Table) where
  d : M.U
  W : D.S.W → M.U
  injW : Function.Injective (W)
  N : D.N → M.U
  injN : Function.Injective (N)
  H {w v : D.S.W} : D.S.Hom w v → M.U
  injH {w v : D.S.W} : Function.Injective (H (w:=w) (v:=v))
  R {w : D.S.W} : D.R.D w → M.U
  injR {w : D.S.W} : Function.Injective (R (w:=w))
  F {w : D.S.W} : D.F.D w → M.U
  injF {w : D.S.W} : Function.Injective (F (w:=w))
  A {w : D.S.W} : D.A.D w → M.U
  injA {w : D.S.W} : Function.Injective (A (w:=w))
  T {w : D.S.W} : D.T.D w → M.U
  injT {w : D.S.W} : Function.Injective (T (w:=w))
  zero :
    M.op (.zero) d d d d d = N (D.zero)
  succ (n : D.N) :
    M.op (.succ) (N n) d d d d = N (D.succ n)
  unit (w : D.S.W) :
    M.op (.unit) (W w) d d d d = H (D.S.unit w)
  comp (w : D.S.W) (v : D.S.W) (u : D.S.W) (f : D.S.Hom w v) (g : D.S.Hom v u) :
    M.op (.comp) (W w) (W v) (W u) (H f) (H g) = H (D.S.comp f g)
  mapR (w : D.S.W) (v : D.S.W) (f : D.S.Hom w v) (x : D.R.D w) :
    M.op (.mapR) (W w) (W v) (H f) (R x) d = R (D.R.map f x)
  mapF (w : D.S.W) (v : D.S.W) (f : D.S.Hom w v) (y : D.F.D w) :
    M.op (.mapF) (W w) (W v) (H f) (F y) d = F (D.F.map f y)
  mapA (w : D.S.W) (v : D.S.W) (f : D.S.Hom w v) (a : D.A.D w) :
    M.op (.mapA) (W w) (W v) (H f) (A a) d = A (D.A.map f a)
  mapT (w : D.S.W) (v : D.S.W) (f : D.S.Hom w v) (t : D.T.D w) :
    M.op (.mapT) (W w) (W v) (H f) (T t) d = T (D.T.map f t)
  readN (i : ℕ) (w : D.S.W) (a : D.A.D w) :
    M.op (.readN i) (W w) (A a) d d d = N ((D.read a).n i)
  readR (i : ℕ) (w : D.S.W) (a : D.A.D w) :
    M.op (.readR i) (W w) (A a) d d d = R ((D.read a).r i)
  readF (i : ℕ) (w : D.S.W) (a : D.A.D w) :
    M.op (.readF i) (W w) (A a) d d d = F ((D.read a).c i)
  number (w : D.S.W) (a : D.A.D w) (n : D.N) :
    M.op (.number) (W w) (A a) (N n) d d = A (D.number a n)
  real (w : D.S.W) (a : D.A.D w) (x : D.R.D w) :
    M.op (.real) (W w) (A a) (R x) d d = A (D.real a x)
  fam (w : D.S.W) (a : D.A.D w) (y : D.F.D w) :
    M.op (.fam) (W w) (A a) (F y) d d = A (D.fam a y)
  flag (w : D.S.W) :
    M.op (.flag) (W w) d d d d = R (D.E w)
  isW (z : M.U) :
    M.test (.isW) z d d d d ↔ ∃ a : D.S.W, W a = z
  isN (z : M.U) :
    M.test (.isN) z d d d d ↔ ∃ a : D.N, N a = z
  isH (w : D.S.W) (v : D.S.W) (z : M.U) :
    M.test (.isH) (W w) (W v) z d d ↔ ∃ a : D.S.Hom w v, H a = z
  isR (w : D.S.W) (z : M.U) :
    M.test (.isR) (W w) z d d d ↔ ∃ a : D.R.D w, R a = z
  isF (w : D.S.W) (z : M.U) :
    M.test (.isF) (W w) z d d d ↔ ∃ a : D.F.D w, F a = z
  isA (w : D.S.W) (z : M.U) :
    M.test (.isA) (W w) z d d d ↔ ∃ a : D.A.D w, A a = z
  isT (w : D.S.W) (z : M.U) :
    M.test (.isT) (W w) z d d d ↔ ∃ a : D.T.D w, T a = z
  rel (i : ℕ) (n : D.N) (j : D.N) :
    M.test (.rel i) (N n) (N j) d d d ↔ D.rel i n j
  chi (n : D.N) (j : D.N) :
    M.test (.chi) (N n) (N j) d d d ↔ D.χ n j
  pay (i : ℕ) (w : D.S.W) :
    M.test (.pay i) (W w) d d d d ↔ D.P i w
  mem (w : D.S.W) (n : D.N) (x : D.R.D w) :
    M.test (.mem) (W w) (N n) (R x) d d ↔ D.m n x
  elem (w : D.S.W) (x : D.R.D w) (y : D.F.D w) :
    M.test (.elem) (W w) (R x) (F y) d d ↔ D.u x y
  mark (i : ℕ) (w : D.S.W) (t : D.T.D w) (a : D.A.D w) :
    M.test (.mark i) (W w) (T t) (A a) d d ↔ D.O i t a
  vote (p : Gate) (w : D.S.W) (t : D.T.D w) (a : D.A.D w) :
    M.test (.vote p) (W w) (T t) (A a) d d ↔ D.V p t a
  authN (l : Low) (w : D.S.W) (x : D.R.D w) (a : D.A.D w) :
    M.test (.authN l) (W w) (R x) (A a) d d ↔ D.AN l x a
  authR (k : ℕ) (l : Low) (w : D.S.W) (y : D.F.D w) (a : D.A.D w) :
    M.test (.authR k l) (W w) (F y) (A a) d d ↔ D.AR k l y a

end R5NewSyntax
