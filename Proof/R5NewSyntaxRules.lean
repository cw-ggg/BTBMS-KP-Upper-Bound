import R5NewSyntaxNumbers
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600
namespace R5NewSyntax
open GapStudy.ThreeSort GapStudy.Refutation R5NewStation
namespace FO
set_option linter.unusedSimpArgs false
variable {M : Model} {D : Table} (C : Chart M D)
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second

def given (p : Prop) [Decidable p] := if p then yes else bad

theorem sat_given (d : M.U) (a : List M.U) (p : Prop) [Decidable p] : sat d a (given p) ↔ p := by
  by_cases e : p <;> simp [given,e,sat_yes,sat_bad]

def challenge : Gate → E → E → E → P
  | .nand p q, w, t, a => both (vote p w t a) (vote q w t a)
  | .bar .num p, w, t, a => exN fun n => vote p w t (number w a n)
  | .bar .real p, w, t, a => exR w fun x => vote p w t (real w a x)
  | _, _, _, _ => bad

def step (w x : E) := allN fun n => imp (mem w n x) <|
  exW fun v => exH w v fun f => mem v (succ n) (mapR w v f x)

def useN (l : Low) (w x a : E) := allW fun v => allH w v fun f => allN fun n =>
  authN l v (mapR w v f x) (number v (mapA w v f a) n)

def useR (k : ℕ) (l : Low) (w y a : E) := allW fun v => allH w v fun f => allR v fun x =>
  authR k l v (mapF w v f y) (real v (mapA w v f a) x)

def reach (i : ℕ) (w : E) (p : E → E → P) := exW fun v => exH w v fun f => both (pay i v) (p v f)

def takeSide (i : ℕ) (w : E) (L R : P) (p : E → E → P) :=
  both (imp L (no R)) (imp (pay (cost i) w) (reach i w p))

def atDuel {w : D.S.W} (i : ℕ) (X : Fibre D.S)
    (L R : ∀ {v}, X.D v → D.A.D v → Prop) (x : X.D w) (a : D.A.D w) :=
  (L x a → ¬R x a) ∧ (D.P (cost i) w → ∃ v, ∃ f : D.S.Hom w v, D.P i v ∧
    (L (X.map f x) (D.A.map f a) ∨ R (X.map f x) (D.A.map f a)))

theorem duel_all {w : D.S.W} {X : Fibre D.S} {L R : ∀ {v}, X.D v → D.A.D v → Prop}
    {x : X.D w} {a : D.A.D w} : D.Duel X (@L) (@R) x a ↔ ∀ i, atDuel (D:=D) i X (@L) (@R) x a :=
  ⟨fun h i => ⟨h.1,h.2 i⟩,fun h => ⟨(h 0).1,fun i => (h i).2⟩⟩

theorem present (X : Type) : (∃ _ : X, True) ↔ Nonempty X :=
  ⟨fun ⟨a,_⟩ => ⟨a⟩,fun ⟨a⟩ => ⟨a,trivial⟩⟩

theorem vec_eq {N R F : Type} (a b : Vec N R F) :
    a = b ↔ ∀ i, a.n i = b.n i ∧ a.r i = b.r i ∧ a.c i = b.c i := by
  constructor
  · rintro rfl i; exact ⟨rfl,rfl,rfl⟩
  cases a; cases b
  intro e
  congr 1
  · exact funext fun i => (e i).1
  · exact funext fun i => (e i).2.1
  exact funext fun i => (e i).2.2

def rule_worlds :=
  exW fun _ => yes
theorem spec_worlds : complete C.d (rule_worlds) ↔
    Nonempty D.S.W := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, isW, exW,
    C.isW, C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff,
    C.injA.eq_iff, C.injT.eq_iff, sat_given, present, sat_bind, sat_block C, rule_worlds,
    complete]

def rule_names :=
  allW fun w => both (exR w fun _ => yes) (both (exF w fun _ => yes) (both (exA w fun _ => yes) (exT w
    fun _ => yes)))
theorem spec_names : complete C.d (rule_names) ↔
    ∀ (w : D.S.W), Nonempty (D.R.D w) ∧ Nonempty (D.F.D w) ∧ Nonempty (D.A.D w) ∧ Nonempty (D.T.D
      w) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, isW, isR,
    isF, isA, isT, allW, exR, exF, exA, exT, C.isW, C.isR, C.isF, C.isA, C.isT, C.injW.eq_iff,
    C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff,
    sat_given, present, sat_bind, sat_block C, rule_names, complete]

def rule_bottom :=
  allW fun w => pay 0 w
theorem spec_bottom : complete C.d (rule_bottom) ↔
    ∀ (w : D.S.W), D.P 0 w := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, isW, pay,
    allW, C.isW, C.pay, C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff,
    C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, sat_given, present, sat_bind, sat_block C,
    rule_bottom, complete]

def rule_drop (i : ℕ) (j : ℕ) :=
  allW fun w => imp (given (i ≤ j)) (imp (pay j w) (pay i w))
theorem spec_drop (i : ℕ) (j : ℕ) : complete C.d (rule_drop i j) ↔
    ∀ (w : D.S.W), i ≤ j → D.P j w → D.P i w := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, isW, pay,
    allW, C.isW, C.pay, C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff,
    C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, sat_given, present, sat_bind, sat_block C,
    rule_drop, complete]

def rule_readN (i : ℕ) :=
  allW fun w => allA w fun a => allN fun n => both (eq (readN i w (number w a n)) (cons (fun j =>
    readN j w a) n i)) (both (eq (readR i w (number w a n)) (readR i w a)) (eq (readF i w (number w
    a n)) (readF i w a)))
theorem spec_readN (i : ℕ) : complete C.d (rule_readN i) ↔
    ∀ (w : D.S.W) (a : D.A.D w) (n : D.N), (D.read (D.number a n)).n i = ((D.read a).number n).n i
      ∧ (D.read (D.number a n)).r i = ((D.read a).number n).r i ∧ (D.read (D.number a n)).c i =
      ((D.read a).number n).c i := by
  cases i <;> simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, readN, readR,
    readF, number, isW, isN, isA, allW, allN, allA, C.readN, C.readR, C.readF, C.number, C.isW,
    C.isN, C.isA, C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff,
    C.injA.eq_iff, C.injT.eq_iff, sat_given, present, sat_bind, sat_block C, rule_readN,
    complete, cons]
  all_goals exact Iff.rfl

def rule_readR (i : ℕ) :=
  allW fun w => allA w fun a => allR w fun x => both (eq (readN i w (real w a x)) (readN i w a)) (both
    (eq (readR i w (real w a x)) (cons (fun j => readR j w a) x i)) (eq (readF i w (real w a x))
    (readF i w a)))
theorem spec_readR (i : ℕ) : complete C.d (rule_readR i) ↔
    ∀ (w : D.S.W) (a : D.A.D w) (x : D.R.D w), (D.read (D.real a x)).n i = ((D.read a).real x).n i
      ∧ (D.read (D.real a x)).r i = ((D.read a).real x).r i ∧ (D.read (D.real a x)).c i =
      ((D.read a).real x).c i := by
  cases i <;> simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, readN, readR,
    readF, real, isW, isR, isA, allW, allR, allA, C.readN, C.readR, C.readF, C.real, C.isW,
    C.isR, C.isA, C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff,
    C.injA.eq_iff, C.injT.eq_iff, sat_given, present, sat_bind, sat_block C, rule_readR,
    complete, cons]
  all_goals exact Iff.rfl

def rule_readF (i : ℕ) :=
  allW fun w => allA w fun a => allF w fun y => both (eq (readN i w (fam w a y)) (readN i w a)) (both
    (eq (readR i w (fam w a y)) (readR i w a)) (eq (readF i w (fam w a y)) (cons (fun j => readF j w
    a) y i)))
theorem spec_readF (i : ℕ) : complete C.d (rule_readF i) ↔
    ∀ (w : D.S.W) (a : D.A.D w) (y : D.F.D w), (D.read (D.fam a y)).n i = ((D.read a).fam y).n i ∧
      (D.read (D.fam a y)).r i = ((D.read a).fam y).r i ∧ (D.read (D.fam a y)).c i = ((D.read
      a).fam y).c i := by
  cases i <;> simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, readN, readR,
    readF, fam, isW, isF, isA, allW, allF, allA, C.readN, C.readR, C.readF, C.fam, C.isW,
    C.isF, C.isA, C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff,
    C.injA.eq_iff, C.injT.eq_iff, sat_given, present, sat_bind, sat_block C, rule_readF,
    complete, cons]
  all_goals exact Iff.rfl

def rule_readMap (i : ℕ) :=
  allW fun w => allW fun v => allH w v fun f => allA w fun a => both (eq (readN i v (mapA w v f a))
    (readN i w a)) (both (eq (readR i v (mapA w v f a)) (mapR w v f (readR i w a))) (eq (readF i v
    (mapA w v f a)) (mapF w v f (readF i w a))))
theorem spec_readMap (i : ℕ) : complete C.d (rule_readMap i) ↔
    ∀ (w : D.S.W) (v : D.S.W) (f : D.S.Hom w v) (a : D.A.D w), (D.read (D.A.map f a)).n i =
      ((D.read a).map id (D.R.map f) (D.F.map f)).n i ∧ (D.read (D.A.map f a)).r i = ((D.read
      a).map id (D.R.map f) (D.F.map f)).r i ∧ (D.read (D.A.map f a)).c i = ((D.read a).map id
      (D.R.map f) (D.F.map f)).c i := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapR, mapF,
    mapA, readN, readR, readF, isW, isH, isA, allW, allH, allA, C.mapR, C.mapF, C.mapA,
    C.readN, C.readR, C.readF, C.isW, C.isH, C.isA, C.injW.eq_iff, C.injN.eq_iff,
    C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, sat_given,
    present, sat_bind, sat_block C, rule_readMap, complete]
  all_goals exact Iff.rfl

def rule_mapN :=
  allW fun w => allW fun v => allH w v fun f => allA w fun a => allN fun n => eq (mapA w v f (number w
    a n)) (number v (mapA w v f a) n)
theorem spec_mapN : complete C.d (rule_mapN) ↔
    ∀ (w : D.S.W) (v : D.S.W) (f : D.S.Hom w v) (a : D.A.D w) (n : D.N), D.A.map f (D.number a n) =
      D.number (D.A.map f a) n := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapA, number,
    isW, isN, isH, isA, allW, allN, allH, allA, C.mapA, C.number, C.isW, C.isN, C.isH, C.isA,
    C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff,
    C.injT.eq_iff, sat_given, present, sat_bind, sat_block C, rule_mapN, complete]

def rule_mapR :=
  allW fun w => allW fun v => allH w v fun f => allA w fun a => allR w fun x => eq (mapA w v f (real w
    a x)) (real v (mapA w v f a) (mapR w v f x))
theorem spec_mapR : complete C.d (rule_mapR) ↔
    ∀ (w : D.S.W) (v : D.S.W) (f : D.S.Hom w v) (a : D.A.D w) (x : D.R.D w), D.A.map f (D.real a x)
      = D.real (D.A.map f a) (D.R.map f x) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapR, mapA,
    real, isW, isH, isR, isA, allW, allH, allR, allA, C.mapR, C.mapA, C.real, C.isW, C.isH,
    C.isR, C.isA, C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff,
    C.injA.eq_iff, C.injT.eq_iff, sat_given, present, sat_bind, sat_block C, rule_mapR,
    complete]

def rule_mapF :=
  allW fun w => allW fun v => allH w v fun f => allA w fun a => allF w fun y => eq (mapA w v f (fam w
    a y)) (fam v (mapA w v f a) (mapF w v f y))
theorem spec_mapF : complete C.d (rule_mapF) ↔
    ∀ (w : D.S.W) (v : D.S.W) (f : D.S.Hom w v) (a : D.A.D w) (y : D.F.D w), D.A.map f (D.fam a y)
      = D.fam (D.A.map f a) (D.F.map f y) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapF, mapA,
    fam, isW, isH, isF, isA, allW, allH, allF, allA, C.mapF, C.mapA, C.fam, C.isW, C.isH,
    C.isF, C.isA, C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff,
    C.injA.eq_iff, C.injT.eq_iff, sat_given, present, sat_bind, sat_block C, rule_mapF,
    complete]

def rule_keepM :=
  allW fun w => allW fun v => allH w v fun f => allN fun n => allR w fun x => imp (mem w n x) (mem v n
    (mapR w v f x))
theorem spec_keepM : complete C.d (rule_keepM) ↔
    ∀ (w : D.S.W) (v : D.S.W) (f : D.S.Hom w v) (n : D.N) (x : D.R.D w), D.m n x → D.m n (D.R.map f
      x) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapR, isW,
    isN, isH, isR, mem, allW, allN, allH, allR, C.mapR, C.isW, C.isN, C.isH, C.isR, C.mem,
    C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff,
    C.injT.eq_iff, sat_given, present, sat_bind, sat_block C, rule_keepM, complete]

def rule_keepU :=
  allW fun w => allW fun v => allH w v fun f => allR w fun x => allF w fun y => imp (elem w x y) (elem
    v (mapR w v f x) (mapF w v f y))
theorem spec_keepU : complete C.d (rule_keepU) ↔
    ∀ (w : D.S.W) (v : D.S.W) (f : D.S.Hom w v) (x : D.R.D w) (y : D.F.D w), D.u x y → D.u (D.R.map
      f x) (D.F.map f y) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapR, mapF,
    isW, isH, isR, isF, elem, allW, allH, allR, allF, C.mapR, C.mapF, C.isW, C.isH, C.isR,
    C.isF, C.elem, C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff,
    C.injA.eq_iff, C.injT.eq_iff, sat_given, present, sat_bind, sat_block C, rule_keepU,
    complete]

def rule_eq (i : ℕ) (j : ℕ) :=
  allW fun w => allT w fun t => allA w fun a => iff (vote (.eq i j) w t a) (eq (readN i w a) (readN j
    w a))
theorem spec_eq (i : ℕ) (j : ℕ) : complete C.d (rule_eq i j) ↔
    ∀ (w : D.S.W) (t : D.T.D w) (a : D.A.D w), D.V (.eq i j) t a ↔ (D.read a).n i = (D.read a).n j := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, readN, isW,
    isA, isT, vote, allW, allA, allT, C.readN, C.isW, C.isA, C.isT, C.vote, C.injW.eq_iff,
    C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff,
    sat_given, present, sat_bind, sat_block C, rule_eq, complete]

def rule_rel (k : ℕ) (i : ℕ) (j : ℕ) :=
  allW fun w => allT w fun t => allA w fun a => iff (vote (.rel k i j) w t a) (rel k (readN i w a)
    (readN j w a))
theorem spec_rel (k : ℕ) (i : ℕ) (j : ℕ) : complete C.d (rule_rel k i j) ↔
    ∀ (w : D.S.W) (t : D.T.D w) (a : D.A.D w), D.V (.rel k i j) t a ↔ D.rel k ((D.read a).n i)
      ((D.read a).n j) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, readN, isW,
    isA, isT, rel, vote, allW, allA, allT, C.readN, C.isW, C.isA, C.isT, C.rel, C.vote,
    C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff,
    C.injT.eq_iff, sat_given, present, sat_bind, sat_block C, rule_rel, complete]

def rule_mem (i : ℕ) (j : ℕ) :=
  allW fun w => allT w fun t => allA w fun a => iff (vote (.mem i j) w t a) (mem w (readN i w a)
    (readR j w a))
theorem spec_mem (i : ℕ) (j : ℕ) : complete C.d (rule_mem i j) ↔
    ∀ (w : D.S.W) (t : D.T.D w) (a : D.A.D w), D.V (.mem i j) t a ↔ D.m ((D.read a).n i) ((D.read
      a).r j) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, readN, readR,
    isW, isA, isT, mem, vote, allW, allA, allT, C.readN, C.readR, C.isW, C.isA, C.isT, C.mem,
    C.vote, C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff,
    C.injA.eq_iff, C.injT.eq_iff, sat_given, present, sat_bind, sat_block C, rule_mem, complete]

def rule_elem (i : ℕ) (j : ℕ) :=
  allW fun w => allT w fun t => allA w fun a => iff (vote (.elem i j) w t a) (elem w (readR i w a)
    (readF j w a))
theorem spec_elem (i : ℕ) (j : ℕ) : complete C.d (rule_elem i j) ↔
    ∀ (w : D.S.W) (t : D.T.D w) (a : D.A.D w), D.V (.elem i j) t a ↔ D.u ((D.read a).r i) ((D.read
      a).c j) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, readR, readF,
    isW, isA, isT, elem, vote, allW, allA, allT, C.readR, C.readF, C.isW, C.isA, C.isT, C.elem,
    C.vote, C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff,
    C.injA.eq_iff, C.injT.eq_iff, sat_given, present, sat_bind, sat_block C, rule_elem,
    complete]

def rule_mark (i : ℕ) (j : ℕ) :=
  allW fun w => allT w fun t => allA w fun a => imp (mark i w t a) (imp (given (j ≤ i)) (mark j w t
    a))
theorem spec_mark (i : ℕ) (j : ℕ) : complete C.d (rule_mark i j) ↔
    ∀ (w : D.S.W) (t : D.T.D w) (a : D.A.D w), D.O i t a → j ≤ i → D.O j t a := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, isW, isA,
    isT, mark, allW, allA, allT, C.isW, C.isA, C.isT, C.mark, C.injW.eq_iff, C.injN.eq_iff,
    C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, sat_given,
    present, sat_bind, sat_block C, rule_mark, complete]

def rule_newN (i : ℕ) :=
  allW fun w => allT w fun t => allA w fun a => imp (mark i w t a) (allN fun n => mark i w t (number w
    a n))
theorem spec_newN (i : ℕ) : complete C.d (rule_newN i) ↔
    ∀ (w : D.S.W) (t : D.T.D w) (a : D.A.D w), D.O i t a → ∀ n, D.O i t (D.number a n) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, number, isW,
    isN, isA, isT, mark, allW, allN, allA, allT, C.number, C.isW, C.isN, C.isA, C.isT, C.mark,
    C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff,
    C.injT.eq_iff, sat_given, present, sat_bind, sat_block C, rule_newN, complete]

def rule_newR (i : ℕ) :=
  allW fun w => allT w fun t => allA w fun a => imp (mark i w t a) (allR w fun x => mark i w t (real w
    a x))
theorem spec_newR (i : ℕ) : complete C.d (rule_newR i) ↔
    ∀ (w : D.S.W) (t : D.T.D w) (a : D.A.D w), D.O i t a → ∀ x, D.O i t (D.real a x) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, real, isW,
    isR, isA, isT, mark, allW, allR, allA, allT, C.real, C.isW, C.isR, C.isA, C.isT, C.mark,
    C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff,
    C.injT.eq_iff, sat_given, present, sat_bind, sat_block C, rule_newR, complete]

def rule_keepO (i : ℕ) :=
  allW fun w => allW fun v => allH w v fun f => allT w fun t => allA w fun a => imp (mark i w t a)
    (mark i v (mapT w v f t) (mapA w v f a))
theorem spec_keepO (i : ℕ) : complete C.d (rule_keepO i) ↔
    ∀ (w : D.S.W) (v : D.S.W) (f : D.S.Hom w v) (t : D.T.D w) (a : D.A.D w), D.O i t a → D.O i
      (D.T.map f t) (D.A.map f a) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapA, mapT,
    isW, isH, isA, isT, mark, allW, allH, allA, allT, C.mapA, C.mapT, C.isW, C.isH, C.isA,
    C.isT, C.mark, C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff,
    C.injA.eq_iff, C.injT.eq_iff, sat_given, present, sat_bind, sat_block C, rule_keepO,
    complete]

def rule_keepV (p : Gate) :=
  allW fun w => allW fun v => allH w v fun f => allT w fun t => allA w fun a => imp (vote p w t a)
    (vote p v (mapT w v f t) (mapA w v f a))
theorem spec_keepV (p : Gate) : complete C.d (rule_keepV p) ↔
    ∀ (w : D.S.W) (v : D.S.W) (f : D.S.Hom w v) (t : D.T.D w) (a : D.A.D w), D.V p t a → D.V p
      (D.T.map f t) (D.A.map f a) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapA, mapT,
    isW, isH, isA, isT, vote, allW, allH, allA, allT, C.mapA, C.mapT, C.isW, C.isH, C.isA,
    C.isT, C.vote, C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff,
    C.injA.eq_iff, C.injT.eq_iff, sat_given, present, sat_bind, sat_block C, rule_keepV,
    complete]

def rule_prepare (i : ℕ) (j : ℕ) :=
  allW fun w => allA w fun a => imp (pay (cost^[i+1] j) w) (reach j w fun v f => exT v fun t => mark i
    v t (mapA w v f a))
theorem spec_prepare (i : ℕ) (j : ℕ) : complete C.d (rule_prepare i j) ↔
    ∀ (w : D.S.W) (a : D.A.D w), D.P (cost^[i+1] j) w → ∃ v, ∃ f : D.S.Hom w v, D.P j v ∧ ∃ t, D.O
      i t (D.A.map f a) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapA, isW,
    isH, isA, isT, pay, mark, allW, allA, exW, exH, exT, C.mapA, C.isW, C.isH, C.isA, C.isT,
    C.pay, C.mark, C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff,
    C.injA.eq_iff, C.injT.eq_iff, sat_given, present, sat_bind, sat_block C, reach,
    rule_prepare, complete]

def rule_makeN (l : Low) (i : ℕ) :=
  allW fun w => allA w fun a => imp (pay (i+1) w) (reach i w fun v f => exR v fun x => useN l v x
    (mapA w v f a))
theorem spec_makeN (l : Low) (i : ℕ) : complete C.d (rule_makeN l i) ↔
    ∀ (w : D.S.W) (a : D.A.D w), D.P (i+1) w → ∃ v, ∃ f : D.S.Hom w v, D.P i v ∧ ∃ x, D.useN l x
      (D.A.map f a) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapR, mapA,
    number, isW, isN, isH, isR, isA, pay, authN, allW, allN, allH, allA, exW, exH, exR, C.mapR,
    C.mapA, C.number, C.isW, C.isN, C.isH, C.isR, C.isA, C.pay, C.authN, C.injW.eq_iff,
    C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff,
    sat_given, present, sat_bind, sat_block C, reach, useN, rule_makeN, complete]
  all_goals exact Iff.rfl

def rule_makeR (k : ℕ) (l : Low) (i : ℕ) :=
  allW fun w => allA w fun a => imp (pay (cost i) w) (reach i w fun v f => exF v fun y => useR k l v y
    (mapA w v f a))
theorem spec_makeR (k : ℕ) (l : Low) (i : ℕ) : complete C.d (rule_makeR k l i) ↔
    ∀ (w : D.S.W) (a : D.A.D w), D.P (cost i) w → ∃ v, ∃ f : D.S.Hom w v, D.P i v ∧ ∃ y, D.useR k l
      y (D.A.map f a) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapF, mapA,
    real, isW, isH, isR, isF, isA, pay, authR, allW, allH, allR, allA, exW, exH, exF, C.mapF,
    C.mapA, C.real, C.isW, C.isH, C.isR, C.isF, C.isA, C.pay, C.authR, C.injW.eq_iff,
    C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff,
    sat_given, present, sat_bind, sat_block C, reach, useR, rule_makeR, complete]
  all_goals exact Iff.rfl

def rule_gate (p : Gate) (i : ℕ) :=
  allW fun w => allT w fun t => allA w fun a => imp (given (0 < p.depth)) (imp (mark p.depth w t a)
    (takeSide i w (vote p w t a) (challenge p w t a) fun v f => either (vote p v (mapT w v f t)
    (mapA w v f a)) (challenge p v (mapT w v f t) (mapA w v f a))))
theorem spec_gate (p : Gate) (i : ℕ) : complete C.d (rule_gate p i) ↔
    ∀ (w : D.S.W) (t : D.T.D w) (a : D.A.D w), 0 < p.depth → D.O p.depth t a → atDuel (D:=D) i D.T
      (@D.V p) (fun {_} => D.challenge p) t a := by
  cases p
  all_goals try cases ‹Kind›
  all_goals simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapA, mapT,
    number, real, isW, isN, isH, isR, isA, isT, pay, mark, vote, allW, allA, allT, exW, exN,
    exH, exR, C.mapA, C.mapT, C.number, C.real, C.isW, C.isN, C.isH, C.isR, C.isA, C.isT,
    C.pay, C.mark, C.vote, C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff,
    C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, sat_given, present, sat_bind, sat_block C,
    takeSide, challenge, reach, rule_gate, complete, Table.challenge]
  all_goals exact Iff.rfl

def rule_duelN (l : Low) (i : ℕ) :=
  allW fun w => allR w fun x => allA w fun a => imp (authN l w x a) (takeSide i w (mem w (readN 0 w a)
    x) (block 0 l w a) fun v f => either (mem v (readN 0 v (mapA w v f a)) (mapR w v f x)) (block 0
    l v (mapA w v f a)))
theorem spec_duelN (l : Low) (i : ℕ) : complete C.d (rule_duelN l i) ↔
    ∀ (w : D.S.W) (x : D.R.D w) (a : D.A.D w), D.AN l x a → atDuel (D:=D) i D.R (fun {_} z u => D.m
      ((D.read u).n 0) z) (fun {_} _ u => D.block 0 l u) x a := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapR, mapA,
    readN, isW, isH, isR, isA, pay, mem, authN, allW, allR, allA, exW, exH, C.mapR, C.mapA,
    C.readN, C.isW, C.isH, C.isR, C.isA, C.pay, C.mem, C.authN, C.injW.eq_iff, C.injN.eq_iff,
    C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, sat_given,
    present, sat_bind, sat_block C, takeSide, block, reach, rule_duelN, complete]
  all_goals exact Iff.rfl

def rule_duelR (k : ℕ) (l : Low) (i : ℕ) :=
  allW fun w => allF w fun y => allA w fun a => imp (authR k l w y a) (takeSide i w (elem w (readR 0 w
    a) y) (block k l w a) fun v f => either (elem v (readR 0 v (mapA w v f a)) (mapF w v f y))
    (block k l v (mapA w v f a)))
theorem spec_duelR (k : ℕ) (l : Low) (i : ℕ) : complete C.d (rule_duelR k l i) ↔
    ∀ (w : D.S.W) (y : D.F.D w) (a : D.A.D w), D.AR k l y a → atDuel (D:=D) i D.F (fun {_} z u =>
      D.u ((D.read u).r 0) z) (fun {_} _ u => D.block k l u) y a := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapF, mapA,
    readR, isW, isH, isF, isA, pay, elem, authR, allW, allF, allA, exW, exH, C.mapF, C.mapA,
    C.readR, C.isW, C.isH, C.isF, C.isA, C.pay, C.elem, C.authR, C.injW.eq_iff, C.injN.eq_iff,
    C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, sat_given,
    present, sat_bind, sat_block C, takeSide, block, reach, rule_duelR, complete]
  all_goals exact Iff.rfl

def rule_through (i : ℕ) :=
  allW fun w => allR w fun x => imp (pay (i+1) w) (imp (mem w zero x) (imp (allW fun v => allH w v fun
    f => imp (pay i v) (step v (mapR w v f x))) (allN fun n => reach i w fun v f => mem v n (mapR w
    v f x))))
theorem spec_through (i : ℕ) : complete C.d (rule_through i) ↔
    ∀ (w : D.S.W) (x : D.R.D w), D.P (i+1) w → D.m D.zero x → (∀ ⦃v⦄ (f : D.S.Hom w v), D.P i v →
      D.Step (D.R.map f x)) → ∀ n, ∃ v, ∃ f : D.S.Hom w v, D.P i v ∧ D.m n (D.R.map f x) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, zero, succ,
    mapR, isW, isN, isH, isR, pay, mem, allW, allN, allH, allR, exW, exH, C.zero, C.succ,
    C.mapR, C.isW, C.isN, C.isH, C.isR, C.pay, C.mem, C.injW.eq_iff, C.injN.eq_iff,
    C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, sat_given,
    present, sat_bind, sat_block C, reach, step, rule_through, complete]
  all_goals exact Iff.rfl

def rule_pass :=
  allW fun w => allW fun v => allH w v fun f => eq (mapR w v f (flag w)) (flag v)
theorem spec_pass : complete C.d (rule_pass) ↔
    ∀ (w : D.S.W) (v : D.S.W) (f : D.S.Hom w v), D.R.map f (D.E w) = D.E v := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapR, flag,
    isW, isH, allW, allH, C.mapR, C.flag, C.isW, C.isH, C.injW.eq_iff, C.injN.eq_iff,
    C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, sat_given,
    present, sat_bind, sat_block C, rule_pass, complete]

def rule_back (i : ℕ) :=
  allW fun w => allN fun n => imp (pay (i+1) w) (imp (mem w n (flag w)) (exW fun v => both (exH w v
    fun _ => yes) (both (pay i v) (exN fun j => both (mem v j (flag v)) (chi j n)))))
theorem spec_back (i : ℕ) : complete C.d (rule_back i) ↔
    ∀ (w : D.S.W) (n : D.N), D.P (i+1) w → D.m n (D.E w) → ∃ v, Nonempty (D.S.Hom w v) ∧ D.P i v ∧
      ∃ j, D.m j (D.E v) ∧ D.χ j n := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, flag, isW,
    isN, isH, chi, pay, mem, allW, allN, exW, exN, exH, C.flag, C.isW, C.isN, C.isH, C.chi,
    C.pay, C.mem, C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff,
    C.injA.eq_iff, C.injT.eq_iff, sat_given, present, sat_bind, sat_block C, rule_back,
    complete]

def rule_zero :=
  rel Raw.zeroIndex zero zero
theorem spec_zero : complete C.d (rule_zero) ↔
    D.rel Raw.zeroIndex D.zero D.zero := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, zero, rel,
    C.zero, C.rel, C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff,
    C.injA.eq_iff, C.injT.eq_iff, sat_given, present, sat_bind, sat_block C, rule_zero,
    complete]

def rule_succ :=
  allN fun n => rel Raw.succIndex n (succ n)
theorem spec_succ : complete C.d (rule_succ) ↔
    ∀ (n : D.N), D.rel Raw.succIndex n (D.succ n) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, succ, isN,
    rel, allN, C.succ, C.isN, C.rel, C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff,
    C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, sat_given, present, sat_bind,
    sat_block C, rule_succ, complete]

def rule_domain (i : ℕ) :=
  allW fun w => allN fun n => imp (mem w n (flag w)) (rel i n n)
theorem spec_domain (q : Arithmetic.Primitive.Presented) : complete C.d (rule_domain (indexOf q.domain_code)) ↔
    ∀ (w : D.S.W) (n : D.N), D.m n (D.E w) → D.rel (indexOf q.domain_code) n n := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, flag, isW,
    isN, rel, mem, allW, allN, C.flag, C.isW, C.isN, C.rel, C.mem, C.injW.eq_iff,
    C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff,
    sat_given, present, sat_bind, sat_block C, rule_domain, complete]

def rule_relation (i : ℕ) :=
  allN fun n => allN fun j => imp (chi n j) (rel i n j)
theorem spec_relation (q : Arithmetic.Primitive.Presented) : complete C.d (rule_relation (indexOf q.relation_code)) ↔
    ∀ (n : D.N) (j : D.N), D.χ n j → D.rel (indexOf q.relation_code) n j := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, isN, rel,
    chi, allN, C.isN, C.rel, C.chi, C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff,
    C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, sat_given, present, sat_bind, sat_block C,
    rule_relation, complete]

def rule_numbers (i : ℕ) :=
  allW fun w => allA w fun a => bind w a (numeric (arith i))
theorem spec_numbers (i : ℕ) (h : D.Rules) : complete C.d (rule_numbers i) ↔
    ∀ (w : D.S.W) (a : D.A.D w), D.eval (D.read a).n (arith i) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, isW, isA,
    allW, allA, C.isW, C.isA, C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff,
    C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, sat_given, present, sat_bind, sat_block C,
    rule_numbers, complete, sat_num C h]

def rule_start (i : ℕ) :=
  exW fun w => both (pay i w) (exN fun n => mem w n (flag w))
theorem spec_start (i : ℕ) : complete C.d (rule_start i) ↔
    D.start i := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, flag, isW,
    isN, pay, mem, exW, exN, C.flag, C.isW, C.isN, C.pay, C.mem, C.injW.eq_iff, C.injN.eq_iff,
    C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, sat_given,
    present, sat_bind, sat_block C, rule_start, complete]
  all_goals exact Iff.rfl
end FO
end R5NewSyntax
