import Capacity.Gate

/-! §5 的站位语言及规则。数域与赋值名都是模型的域。`read` 只给各个
标准下标的投影，不要求每个外部赋值都被命名。数论部分另行解释。 -/
set_option autoImplicit false
noncomputable section
namespace R5NewStation
open GapStudy.Refutation GapStudy.ThreeSort

structure Table where
  S : Site
  N : Type
  zero : N
  succ : N → N
  rel : ℕ → N → N → Prop
  χ : N → N → Prop
  P : ℕ → S.W → Prop
  R : Fibre S
  F : Fibre S
  A : Fibre S
  T : Fibre S
  read {w} : A.D w → Vec N (R.D w) (F.D w)
  number {w} : A.D w → N → A.D w
  real {w} : A.D w → R.D w → A.D w
  fam {w} : A.D w → F.D w → A.D w
  m {w} : N → R.D w → Prop
  u {w} : R.D w → F.D w → Prop
  E (w) : R.D w
  O (d : ℕ) {w} : T.D w → A.D w → Prop
  V (p : Gate) {w} : T.D w → A.D w → Prop
  AN (p : Low) {w} : R.D w → A.D w → Prop
  AR (k : ℕ) (p : Low) {w} : F.D w → A.D w → Prop

def cost (b : ℕ) := 2*b+2

namespace Table
section
variable (D : Table) {w v : D.S.W}

def challenge (p : Gate) (t : D.T.D w) (a : D.A.D w) : Prop :=
  match p with
  | .nand p q => D.V p t a ∧ D.V q t a
  | .bar .num p => ∃ n, D.V p t (D.number a n)
  | .bar .real p => ∃ x, D.V p t (D.real a x)
  | _ => False

def block (k : ℕ) (p : Low) : D.A.D w → Prop :=
  Nat.rec (motive:=fun _ => D.A.D w → Prop)
    (fun a => ∃ t, D.O (Gate.matrix p).depth t a ∧ D.V (Gate.matrix p) t a)
    (fun _ next a => ∃ y, next (D.fam a y)) k

def Step (X : D.R.D w) := ∀ n, D.m n X → ∃ v, ∃ f : D.S.Hom w v, D.m (D.succ n) (D.R.map f X)

def start (i : ℕ) := ∃ w, D.P i w ∧ ∃ n, D.m n (D.E w)

def Duel (X : Fibre D.S) (L C : ∀ {w}, X.D w → D.A.D w → Prop) (x : X.D w) (a : D.A.D w) :=
  (L x a → C x a → False) ∧ ∀ b, D.P (cost b) w →
    ∃ v, ∃ f : D.S.Hom w v, D.P b v ∧
      (L (X.map f x) (D.A.map f a) ∨ C (X.map f x) (D.A.map f a))

def useN (p : Low) (X : D.R.D w) (a : D.A.D w) :=
  ∀ ⦃v⦄ (f : D.S.Hom w v) (n : D.N), D.AN p (D.R.map f X) (D.number (D.A.map f a) n)

def useR (k : ℕ) (p : Low) (Y : D.F.D w) (a : D.A.D w) :=
  ∀ ⦃v⦄ (f : D.S.Hom w v) (X : D.R.D v), D.AR k p (D.F.map f Y) (D.real (D.A.map f a) X)

end
variable (D : Table)
structure Rules : Prop where
  worlds : Nonempty D.S.W
  names (w) : Nonempty (D.R.D w) ∧ Nonempty (D.F.D w) ∧ Nonempty (D.A.D w) ∧ Nonempty (D.T.D w)
  bottom (w) : D.P 0 w
  drop {i j w} : i ≤ j → D.P j w → D.P i w
  readN {w} (a : D.A.D w) (n) : D.read (D.number a n) = (D.read a).number n
  readR {w} (a : D.A.D w) (x) : D.read (D.real a x) = (D.read a).real x
  readF {w} (a : D.A.D w) (y) : D.read (D.fam a y) = (D.read a).fam y
  readMap {w v} (f : D.S.Hom w v) (a) :
    D.read (D.A.map f a) = (D.read a).map id (D.R.map f) (D.F.map f)
  mapN {w v} (f : D.S.Hom w v) (a n) : D.A.map f (D.number a n) = D.number (D.A.map f a) n
  mapR {w v} (f : D.S.Hom w v) (a x) : D.A.map f (D.real a x) = D.real (D.A.map f a) (D.R.map f x)
  mapF {w v} (f : D.S.Hom w v) (a y) : D.A.map f (D.fam a y) = D.fam (D.A.map f a) (D.F.map f y)
  keepM {w v} (f : D.S.Hom w v) {n X} : D.m n X → D.m n (D.R.map f X)
  keepU {w v} (f : D.S.Hom w v) {X Y} : D.u X Y → D.u (D.R.map f X) (D.F.map f Y)
  eq {w} (i j) (t : D.T.D w) (a) : D.V (.eq i j) t a ↔ (D.read a).n i = (D.read a).n j
  rel {w} (k i j) (t : D.T.D w) (a) : D.V (.rel k i j) t a ↔ D.rel k ((D.read a).n i) ((D.read a).n j)
  mem {w} (i j) (t : D.T.D w) (a) : D.V (.mem i j) t a ↔ D.m ((D.read a).n i) ((D.read a).r j)
  elem {w} (i j) (t : D.T.D w) (a) : D.V (.elem i j) t a ↔ D.u ((D.read a).r i) ((D.read a).c j)
  mark {w d e} {t : D.T.D w} {a} : D.O d t a → e ≤ d → D.O e t a
  newN {w d} {t : D.T.D w} {a} : D.O d t a → ∀ n, D.O d t (D.number a n)
  newR {w d} {t : D.T.D w} {a} : D.O d t a → ∀ x, D.O d t (D.real a x)
  keepO {w v} (f : D.S.Hom w v) {d t a} : D.O d t a → D.O d (D.T.map f t) (D.A.map f a)
  keepV {w v} (f : D.S.Hom w v) {p t a} : D.V p t a → D.V p (D.T.map f t) (D.A.map f a)
  prepare (d b) {w} (a : D.A.D w) : D.P (cost^[d+1] b) w →
    ∃ v, ∃ f : D.S.Hom w v, D.P b v ∧ ∃ t, D.O d t (D.A.map f a)
  gate (p : Gate) {w} (t : D.T.D w) (a) : 0 < p.depth → D.O p.depth t a →
    D.Duel D.T (@D.V p) (fun {_} => D.challenge p) t a
  makeN (p b) {w} (a : D.A.D w) : D.P (b+1) w →
    ∃ v, ∃ f : D.S.Hom w v, D.P b v ∧ ∃ X, D.useN p X (D.A.map f a)
  makeR (k p b) {w} (a : D.A.D w) : D.P (cost b) w →
    ∃ v, ∃ f : D.S.Hom w v, D.P b v ∧ ∃ Y, D.useR k p Y (D.A.map f a)
  duelN (p) {w} (X : D.R.D w) (a) : D.AN p X a →
    D.Duel D.R (fun {_} x z => D.m ((D.read z).n 0) x) (fun {_} _ z => D.block 0 p z) X a
  duelR (k p) {w} (Y : D.F.D w) (a) : D.AR k p Y a →
    D.Duel D.F (fun {_} y z => D.u ((D.read z).r 0) y) (fun {_} _ z => D.block k p z) Y a
  through (b) {w} (X : D.R.D w) : D.P (b+1) w → D.m D.zero X →
    (∀ ⦃v⦄ (f : D.S.Hom w v), D.P b v → D.Step (D.R.map f X)) →
    ∀ n, ∃ v, ∃ f : D.S.Hom w v, D.P b v ∧ D.m n (D.R.map f X)
  pass {w v} (f : D.S.Hom w v) : D.R.map f (D.E w) = D.E v
  back (b w n) : D.P (b+1) w → D.m n (D.E w) →
    ∃ v, Nonempty (D.S.Hom w v) ∧ D.P b v ∧ ∃ j, D.m j (D.E v) ∧ D.χ j n

variable {D} (h : D.Rules) {w v : D.S.W}
include h

theorem Rules.keepBlock (f : D.S.Hom w v) {k p} {a : D.A.D w} (e : D.block k p a) :
    D.block k p (D.A.map f a) := by
  induction k generalizing a with
  | zero =>
    obtain ⟨t,o,j⟩ := e
    exact ⟨D.T.map f t,h.keepO f o,h.keepV f j⟩
  | succ k ih =>
    obtain ⟨y,j⟩ := e
    exact ⟨D.F.map f y,by rw [← h.mapF]; exact ih j⟩

theorem Rules.start_mono {i j} (e : i ≤ j) (a : D.start j) : D.start i := by
  obtain ⟨w,b,n,t⟩ := a
  exact ⟨w,h.drop e b,n,t⟩
end Table
end R5NewStation
