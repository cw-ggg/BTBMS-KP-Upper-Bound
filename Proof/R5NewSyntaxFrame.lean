import R5NewSyntaxExpr
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600
namespace R5NewSyntax
open GapStudy.ThreeSort GapStudy.Refutation R5NewStation
namespace FO
set_option linter.unusedSimpArgs false
variable {M : Model} {D : Table} (C : Chart M D)

variable (d : M.U)
theorem in_image {X Y : Type} (f : X → Y) (x : X) : ∃ y, f y = f x := ⟨x,rfl⟩

def complete (d : M.U) (p : P) := sat d [] p

def choose (ps : List P) (i : ℕ) : P := ps.getD i yes

theorem choose_ok {ps : List P} (h : ∀ p ∈ ps, complete d p) (i : ℕ) : complete d (choose ps i) := by
  unfold choose List.getD
  cases e : ps[i]? with
  | none => exact sat_yes _ _
  | some p => exact h p (List.mem_of_getElem? e)

theorem choose_back {ps : List P} (h : ∀ i, complete d (choose ps i)) : ∀ p ∈ ps, complete d p := by
  intro p hp
  obtain ⟨i,e⟩ := List.mem_iff_getElem?.mp hp
  simpa [choose,List.getD,e] using h i

def lawzero :=
  isN (zero )
theorem goodzero : complete C.d (lawzero) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, zero, isN,
    C.zero, C.isN, C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff,
    C.injA.eq_iff, C.injT.eq_iff, lawzero, complete, Fibre.one, Fibre.two, in_image, eq_self,
    forall_const, implies_true]

def lawsucc :=
  allN fun n => isN (succ n)
theorem goodsucc : complete C.d (lawsucc) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, succ, isN,
    allN, C.succ, C.isN, C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff,
    C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, lawsucc, complete, Fibre.one, Fibre.two,
    in_image, eq_self, forall_const, implies_true]

def lawunit :=
  allW fun w => isH w w (unit w)
theorem goodunit : complete C.d (lawunit) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, unit, isW,
    isH, allW, C.unit, C.isW, C.isH, C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff,
    C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, lawunit, complete, Fibre.one,
    Fibre.two, in_image, eq_self, forall_const, implies_true]

def lawcomp :=
  allW fun w => allW fun v => allW fun u => allH w v fun f => allH v u fun g => isH w u (comp w v u f g)
theorem goodcomp : complete C.d (lawcomp) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, comp, isW,
    isH, allW, allH, C.comp, C.isW, C.isH, C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff,
    C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, lawcomp, complete, Fibre.one,
    Fibre.two, in_image, eq_self, forall_const, implies_true]

def lawmapR :=
  allW fun w => allW fun v => allH w v fun f => allR w fun x => isR v (mapR w v f x)
theorem goodmapR : complete C.d (lawmapR) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapR, isW,
    isH, isR, allW, allH, allR, C.mapR, C.isW, C.isH, C.isR, C.injW.eq_iff, C.injN.eq_iff,
    C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, lawmapR,
    complete, Fibre.one, Fibre.two, in_image, eq_self, forall_const, implies_true]

def lawmapF :=
  allW fun w => allW fun v => allH w v fun f => allF w fun y => isF v (mapF w v f y)
theorem goodmapF : complete C.d (lawmapF) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapF, isW,
    isH, isF, allW, allH, allF, C.mapF, C.isW, C.isH, C.isF, C.injW.eq_iff, C.injN.eq_iff,
    C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, lawmapF,
    complete, Fibre.one, Fibre.two, in_image, eq_self, forall_const, implies_true]

def lawmapA :=
  allW fun w => allW fun v => allH w v fun f => allA w fun a => isA v (mapA w v f a)
theorem goodmapA : complete C.d (lawmapA) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapA, isW,
    isH, isA, allW, allH, allA, C.mapA, C.isW, C.isH, C.isA, C.injW.eq_iff, C.injN.eq_iff,
    C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, lawmapA,
    complete, Fibre.one, Fibre.two, in_image, eq_self, forall_const, implies_true]

def lawmapT :=
  allW fun w => allW fun v => allH w v fun f => allT w fun t => isT v (mapT w v f t)
theorem goodmapT : complete C.d (lawmapT) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapT, isW,
    isH, isT, allW, allH, allT, C.mapT, C.isW, C.isH, C.isT, C.injW.eq_iff, C.injN.eq_iff,
    C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, lawmapT,
    complete, Fibre.one, Fibre.two, in_image, eq_self, forall_const, implies_true]

def lawreadN (i : ℕ) :=
  allW fun w => allA w fun a => isN (readN i w a)
theorem goodreadN (i : ℕ) : complete C.d (lawreadN i) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, readN, isW,
    isN, isA, allW, allA, C.readN, C.isW, C.isN, C.isA, C.injW.eq_iff, C.injN.eq_iff,
    C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, lawreadN,
    complete, Fibre.one, Fibre.two, in_image, eq_self, forall_const, implies_true]

def lawreadR (i : ℕ) :=
  allW fun w => allA w fun a => isR w (readR i w a)
theorem goodreadR (i : ℕ) : complete C.d (lawreadR i) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, readR, isW,
    isR, isA, allW, allA, C.readR, C.isW, C.isR, C.isA, C.injW.eq_iff, C.injN.eq_iff,
    C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, lawreadR,
    complete, Fibre.one, Fibre.two, in_image, eq_self, forall_const, implies_true]

def lawreadF (i : ℕ) :=
  allW fun w => allA w fun a => isF w (readF i w a)
theorem goodreadF (i : ℕ) : complete C.d (lawreadF i) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, readF, isW,
    isF, isA, allW, allA, C.readF, C.isW, C.isF, C.isA, C.injW.eq_iff, C.injN.eq_iff,
    C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, lawreadF,
    complete, Fibre.one, Fibre.two, in_image, eq_self, forall_const, implies_true]

def lawnumber :=
  allW fun w => allA w fun a => allN fun n => isA w (number w a n)
theorem goodnumber : complete C.d (lawnumber) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, number, isW,
    isN, isA, allW, allN, allA, C.number, C.isW, C.isN, C.isA, C.injW.eq_iff, C.injN.eq_iff,
    C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, lawnumber,
    complete, Fibre.one, Fibre.two, in_image, eq_self, forall_const, implies_true]

def lawreal :=
  allW fun w => allA w fun a => allR w fun x => isA w (real w a x)
theorem goodreal : complete C.d (lawreal) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, real, isW,
    isR, isA, allW, allR, allA, C.real, C.isW, C.isR, C.isA, C.injW.eq_iff, C.injN.eq_iff,
    C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, lawreal,
    complete, Fibre.one, Fibre.two, in_image, eq_self, forall_const, implies_true]

def lawfam :=
  allW fun w => allA w fun a => allF w fun y => isA w (fam w a y)
theorem goodfam : complete C.d (lawfam) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, fam, isW,
    isF, isA, allW, allF, allA, C.fam, C.isW, C.isF, C.isA, C.injW.eq_iff, C.injN.eq_iff,
    C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, lawfam,
    complete, Fibre.one, Fibre.two, in_image, eq_self, forall_const, implies_true]

def lawflag :=
  allW fun w => isR w (flag w)
theorem goodflag : complete C.d (lawflag) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, flag, isW,
    isR, allW, C.flag, C.isW, C.isR, C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff,
    C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, lawflag, complete, Fibre.one,
    Fibre.two, in_image, eq_self, forall_const, implies_true]

def lawoneR :=
  allW fun w => allR w fun x => eq (mapR w w (unit w) x) x
theorem goodoneR : complete C.d (lawoneR) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, unit, mapR,
    isW, isR, allW, allR, C.unit, C.mapR, C.isW, C.isR, C.injW.eq_iff, C.injN.eq_iff,
    C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, lawoneR,
    complete, Fibre.one, Fibre.two, in_image, eq_self, forall_const, implies_true]

def lawtwoR :=
  allW fun w => allW fun v => allW fun u => allH w v fun f => allH v u fun g => allR w fun x => eq (mapR w u (comp w v u f g) x) (mapR v u g (mapR w v f x))
theorem goodtwoR : complete C.d (lawtwoR) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, comp, mapR,
    isW, isH, isR, allW, allH, allR, C.comp, C.mapR, C.isW, C.isH, C.isR, C.injW.eq_iff,
    C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff,
    lawtwoR, complete, Fibre.one, Fibre.two, in_image, eq_self, forall_const, implies_true]

def lawoneF :=
  allW fun w => allF w fun y => eq (mapF w w (unit w) y) y
theorem goodoneF : complete C.d (lawoneF) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, unit, mapF,
    isW, isF, allW, allF, C.unit, C.mapF, C.isW, C.isF, C.injW.eq_iff, C.injN.eq_iff,
    C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, lawoneF,
    complete, Fibre.one, Fibre.two, in_image, eq_self, forall_const, implies_true]

def lawtwoF :=
  allW fun w => allW fun v => allW fun u => allH w v fun f => allH v u fun g => allF w fun y => eq (mapF w u (comp w v u f g) y) (mapF v u g (mapF w v f y))
theorem goodtwoF : complete C.d (lawtwoF) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, comp, mapF,
    isW, isH, isF, allW, allH, allF, C.comp, C.mapF, C.isW, C.isH, C.isF, C.injW.eq_iff,
    C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff,
    lawtwoF, complete, Fibre.one, Fibre.two, in_image, eq_self, forall_const, implies_true]

def lawoneA :=
  allW fun w => allA w fun a => eq (mapA w w (unit w) a) a
theorem goodoneA : complete C.d (lawoneA) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, unit, mapA,
    isW, isA, allW, allA, C.unit, C.mapA, C.isW, C.isA, C.injW.eq_iff, C.injN.eq_iff,
    C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, lawoneA,
    complete, Fibre.one, Fibre.two, in_image, eq_self, forall_const, implies_true]

def lawtwoA :=
  allW fun w => allW fun v => allW fun u => allH w v fun f => allH v u fun g => allA w fun a => eq (mapA w u (comp w v u f g) a) (mapA v u g (mapA w v f a))
theorem goodtwoA : complete C.d (lawtwoA) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, comp, mapA,
    isW, isH, isA, allW, allH, allA, C.comp, C.mapA, C.isW, C.isH, C.isA, C.injW.eq_iff,
    C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff,
    lawtwoA, complete, Fibre.one, Fibre.two, in_image, eq_self, forall_const, implies_true]

def lawoneT :=
  allW fun w => allT w fun t => eq (mapT w w (unit w) t) t
theorem goodoneT : complete C.d (lawoneT) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, unit, mapT,
    isW, isT, allW, allT, C.unit, C.mapT, C.isW, C.isT, C.injW.eq_iff, C.injN.eq_iff,
    C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, lawoneT,
    complete, Fibre.one, Fibre.two, in_image, eq_self, forall_const, implies_true]

def lawtwoT :=
  allW fun w => allW fun v => allW fun u => allH w v fun f => allH v u fun g => allT w fun t => eq (mapT w u (comp w v u f g) t) (mapT v u g (mapT w v f t))
theorem goodtwoT : complete C.d (lawtwoT) := by
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, comp, mapT,
    isW, isH, isT, allW, allH, allT, C.comp, C.mapT, C.isW, C.isH, C.isT, C.injW.eq_iff,
    C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff,
    lawtwoT, complete, Fibre.one, Fibre.two, in_image, eq_self, forall_const, implies_true]

def frames (i : ℕ) := [
  lawzero,
  lawsucc,
  lawunit,
  lawcomp,
  lawmapR,
  lawmapF,
  lawmapA,
  lawmapT,
  lawreadN i,
  lawreadR i,
  lawreadF i,
  lawnumber,
  lawreal,
  lawfam,
  lawflag,
  lawoneR,
  lawtwoR,
  lawoneF,
  lawtwoF,
  lawoneA,
  lawtwoA,
  lawoneT,
  lawtwoT]

theorem frames_ok (i : ℕ) : ∀ p ∈ frames i, complete C.d p := by
  simp only [frames,List.forall_mem_cons,List.forall_mem_nil,and_true]
  exact ⟨goodzero C, goodsucc C, goodunit C, goodcomp C, goodmapR C, goodmapF C, goodmapA C, goodmapT C, goodreadN C i, goodreadR C i, goodreadF C i, goodnumber C, goodreal C, goodfam C, goodflag C, goodoneR C, goodtwoR C, goodoneF C, goodtwoF C, goodoneA C, goodtwoA C, goodoneT C, goodtwoT C,by simp⟩

structure Frame (d : M.U) : Prop where
  zero :
    M.test .isN (M.op (.zero) d d d d d) d d d d
  succ (n : M.U) :
    M.test .isN n d d d d →
    M.test .isN (M.op (.succ) n d d d d) d d d d
  unit (w : M.U) :
    M.test .isW w d d d d →
    M.test .isH w w (M.op (.unit) w d d d d) d d
  comp (w v u f g : M.U) :
    M.test .isW w d d d d →
    M.test .isW v d d d d →
    M.test .isW u d d d d →
    M.test .isH w v f d d →
    M.test .isH v u g d d →
    M.test .isH w u (M.op (.comp) w v u f g) d d
  mapR (w v f x : M.U) :
    M.test .isW w d d d d →
    M.test .isW v d d d d →
    M.test .isH w v f d d →
    M.test .isR w x d d d →
    M.test .isR v (M.op (.mapR) w v f x d) d d d
  mapF (w v f y : M.U) :
    M.test .isW w d d d d →
    M.test .isW v d d d d →
    M.test .isH w v f d d →
    M.test .isF w y d d d →
    M.test .isF v (M.op (.mapF) w v f y d) d d d
  mapA (w v f a : M.U) :
    M.test .isW w d d d d →
    M.test .isW v d d d d →
    M.test .isH w v f d d →
    M.test .isA w a d d d →
    M.test .isA v (M.op (.mapA) w v f a d) d d d
  mapT (w v f t : M.U) :
    M.test .isW w d d d d →
    M.test .isW v d d d d →
    M.test .isH w v f d d →
    M.test .isT w t d d d →
    M.test .isT v (M.op (.mapT) w v f t d) d d d
  readN (i : ℕ) (w a : M.U) :
    M.test .isW w d d d d →
    M.test .isA w a d d d →
    M.test .isN (M.op (.readN i) w a d d d) d d d d
  readR (i : ℕ) (w a : M.U) :
    M.test .isW w d d d d →
    M.test .isA w a d d d →
    M.test .isR w (M.op (.readR i) w a d d d) d d d
  readF (i : ℕ) (w a : M.U) :
    M.test .isW w d d d d →
    M.test .isA w a d d d →
    M.test .isF w (M.op (.readF i) w a d d d) d d d
  number (w a n : M.U) :
    M.test .isW w d d d d →
    M.test .isA w a d d d →
    M.test .isN n d d d d →
    M.test .isA w (M.op (.number) w a n d d) d d d
  real (w a x : M.U) :
    M.test .isW w d d d d →
    M.test .isA w a d d d →
    M.test .isR w x d d d →
    M.test .isA w (M.op (.real) w a x d d) d d d
  fam (w a y : M.U) :
    M.test .isW w d d d d →
    M.test .isA w a d d d →
    M.test .isF w y d d d →
    M.test .isA w (M.op (.fam) w a y d d) d d d
  flag (w : M.U) :
    M.test .isW w d d d d →
    M.test .isR w (M.op (.flag) w d d d d) d d d
  oneR (w x : M.U) :
    M.test .isW w d d d d →
    M.test .isR w x d d d →
    (M.op .mapR w w (M.op .unit w d d d d) x d) = x
  twoR (w v u f g x : M.U) :
    M.test .isW w d d d d →
    M.test .isW v d d d d →
    M.test .isW u d d d d →
    M.test .isH w v f d d →
    M.test .isH v u g d d →
    M.test .isR w x d d d →
    (M.op .mapR w u (M.op .comp w v u f g) x d) = (M.op .mapR v u g (M.op .mapR w v f x d) d)
  oneF (w y : M.U) :
    M.test .isW w d d d d →
    M.test .isF w y d d d →
    (M.op .mapF w w (M.op .unit w d d d d) y d) = y
  twoF (w v u f g y : M.U) :
    M.test .isW w d d d d →
    M.test .isW v d d d d →
    M.test .isW u d d d d →
    M.test .isH w v f d d →
    M.test .isH v u g d d →
    M.test .isF w y d d d →
    (M.op .mapF w u (M.op .comp w v u f g) y d) = (M.op .mapF v u g (M.op .mapF w v f y d) d)
  oneA (w a : M.U) :
    M.test .isW w d d d d →
    M.test .isA w a d d d →
    (M.op .mapA w w (M.op .unit w d d d d) a d) = a
  twoA (w v u f g a : M.U) :
    M.test .isW w d d d d →
    M.test .isW v d d d d →
    M.test .isW u d d d d →
    M.test .isH w v f d d →
    M.test .isH v u g d d →
    M.test .isA w a d d d →
    (M.op .mapA w u (M.op .comp w v u f g) a d) = (M.op .mapA v u g (M.op .mapA w v f a d) d)
  oneT (w t : M.U) :
    M.test .isW w d d d d →
    M.test .isT w t d d d →
    (M.op .mapT w w (M.op .unit w d d d d) t d) = t
  twoT (w v u f g t : M.U) :
    M.test .isW w d d d d →
    M.test .isW v d d d d →
    M.test .isW u d d d d →
    M.test .isH w v f d d →
    M.test .isH v u g d d →
    M.test .isT w t d d d →
    (M.op .mapT w u (M.op .comp w v u f g) t d) = (M.op .mapT v u g (M.op .mapT w v f t d) d)

theorem frame_of (h : ∀ i, ∀ p ∈ frames i, complete d p) : Frame d := by
  constructor
  · have e := h 0 (lawzero) (by simp [frames])
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, zero, isN,
    lawzero, complete] at e
    exact e
  · have e := h 0 (lawsucc) (by simp [frames])
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, succ, isN,
    allN, lawsucc, complete] at e
    exact fun n hn => e n hn
  · have e := h 0 (lawunit) (by simp [frames])
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, unit, isW,
    isH, allW, lawunit, complete] at e
    exact fun w hw => e w hw
  · have e := h 0 (lawcomp) (by simp [frames])
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, comp, isW,
    isH, allW, allH, lawcomp, complete] at e
    exact fun w v u f g hw hv hu hf hg => e w hw v hv u hu f hf g hg
  · have e := h 0 (lawmapR) (by simp [frames])
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapR, isW,
    isH, isR, allW, allH, allR, lawmapR, complete] at e
    exact fun w v f x hw hv hf hx => e w hw v hv f hf x hx
  · have e := h 0 (lawmapF) (by simp [frames])
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapF, isW,
    isH, isF, allW, allH, allF, lawmapF, complete] at e
    exact fun w v f y hw hv hf hy => e w hw v hv f hf y hy
  · have e := h 0 (lawmapA) (by simp [frames])
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapA, isW,
    isH, isA, allW, allH, allA, lawmapA, complete] at e
    exact fun w v f a hw hv hf ha => e w hw v hv f hf a ha
  · have e := h 0 (lawmapT) (by simp [frames])
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapT, isW,
    isH, isT, allW, allH, allT, lawmapT, complete] at e
    exact fun w v f t hw hv hf ht => e w hw v hv f hf t ht
  · intro i
    have e := h i (lawreadN i) (by simp [frames])
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, readN, isW,
    isN, isA, allW, allA, lawreadN, complete] at e
    exact fun w a hw ha => e w hw a ha
  · intro i
    have e := h i (lawreadR i) (by simp [frames])
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, readR, isW,
    isR, isA, allW, allA, lawreadR, complete] at e
    exact fun w a hw ha => e w hw a ha
  · intro i
    have e := h i (lawreadF i) (by simp [frames])
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, readF, isW,
    isF, isA, allW, allA, lawreadF, complete] at e
    exact fun w a hw ha => e w hw a ha
  · have e := h 0 (lawnumber) (by simp [frames])
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, number, isW,
    isN, isA, allW, allN, allA, lawnumber, complete] at e
    exact fun w a n hw ha hn => e w hw a ha n hn
  · have e := h 0 (lawreal) (by simp [frames])
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, real, isW,
    isR, isA, allW, allR, allA, lawreal, complete] at e
    exact fun w a x hw ha hx => e w hw a ha x hx
  · have e := h 0 (lawfam) (by simp [frames])
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, fam, isW,
    isF, isA, allW, allF, allA, lawfam, complete] at e
    exact fun w a y hw ha hy => e w hw a ha y hy
  · have e := h 0 (lawflag) (by simp [frames])
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, flag, isW,
    isR, allW, lawflag, complete] at e
    exact fun w hw => e w hw
  · have e := h 0 (lawoneR) (by simp [frames])
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, unit, mapR,
    isW, isR, allW, allR, lawoneR, complete] at e
    exact fun w x hw hx => e w hw x hx
  · have e := h 0 (lawtwoR) (by simp [frames])
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, comp, mapR,
    isW, isH, isR, allW, allH, allR, lawtwoR, complete] at e
    exact fun w v u f g x hw hv hu hf hg hx => e w hw v hv u hu f hf g hg x hx
  · have e := h 0 (lawoneF) (by simp [frames])
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, unit, mapF,
    isW, isF, allW, allF, lawoneF, complete] at e
    exact fun w y hw hy => e w hw y hy
  · have e := h 0 (lawtwoF) (by simp [frames])
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, comp, mapF,
    isW, isH, isF, allW, allH, allF, lawtwoF, complete] at e
    exact fun w v u f g y hw hv hu hf hg hy => e w hw v hv u hu f hf g hg y hy
  · have e := h 0 (lawoneA) (by simp [frames])
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, unit, mapA,
    isW, isA, allW, allA, lawoneA, complete] at e
    exact fun w a hw ha => e w hw a ha
  · have e := h 0 (lawtwoA) (by simp [frames])
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, comp, mapA,
    isW, isH, isA, allW, allH, allA, lawtwoA, complete] at e
    exact fun w v u f g a hw hv hu hf hg ha => e w hw v hv u hu f hf g hg a ha
  · have e := h 0 (lawoneT) (by simp [frames])
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, unit, mapT,
    isW, isT, allW, allT, lawoneT, complete] at e
    exact fun w t hw ht => e w hw t ht
  · have e := h 0 (lawtwoT) (by simp [frames])
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, comp, mapT,
    isW, isH, isT, allW, allH, allT, lawtwoT, complete] at e
    exact fun w v u f g t hw hv hu hf hg ht => e w hw v hv u hu f hf g hg t ht
end FO
end R5NewSyntax
