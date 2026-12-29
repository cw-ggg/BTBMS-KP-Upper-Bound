import R5NewSyntaxEnum
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600
namespace R5NewSyntax
open GapStudy.ThreeSort GapStudy.Refutation R5NewStation
namespace FO
set_option linter.unusedSimpArgs false
variable {M : Model} {D : Table} (C : Chart M D)

/-- 一元公式允许有限多个参数。这里只有已知是世界的输入，最后统一补守卫。 -/
def Named (P : D.S.W → Prop) :=
  ∃ b : List M.U, ∃ p : FO.P, ∀ w, sat C.d (C.W w :: b) p ↔ P w

theorem starts (i : ℕ) : Named C (fun w => D.P i w ∧ ∃ n, D.m n (D.E w)) := by
  refine ⟨[],both (pay i (var 0)) (exN fun n => mem (var 0) n (flag (var 0))),fun w => ?_⟩
  simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
    sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, flag, isN,
    pay, mem, exN, C.flag, C.isN, C.pay, C.mem, C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff,
    C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, sat_given, present, sat_bind,
    sat_block C]

theorem targets (w : D.S.W) (r : D.Need w) (i : ℕ) : Named C
    (fun v => D.P i v ∧ ∃ f : D.S.Hom w v, D.holds f r) := by
  cases r with
  | prepare d a =>
    refine ⟨[C.A a, C.W w],
      both (pay i (var 2)) (exH (var 0) (var 2) fun f => exT (var 2) fun t => mark d (var 2) t
        (mapA (var 0) (var 2) f (var 1))),fun v => ?_⟩
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
      sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapA, isH,
      isT, pay, mark, exH, exT, C.mapA, C.isH, C.isT, C.pay, C.mark, C.injW.eq_iff,
      C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff,
      sat_given, present, sat_bind, sat_block C, Table.holds]
  | makeN l a =>
    refine ⟨[C.A a, C.W w],
      both (pay i (var 2)) (exH (var 0) (var 2) fun f => exR (var 2) fun x => useN l (var 2) x
        (mapA (var 0) (var 2) f (var 1))),fun v => ?_⟩
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
      sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapR, mapA,
      number, isW, isN, isH, isR, pay, authN, allW, allN, allH, exH, exR, C.mapR, C.mapA,
      C.number, C.isW, C.isN, C.isH, C.isR, C.pay, C.authN, C.injW.eq_iff, C.injN.eq_iff,
      C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, sat_given,
      present, sat_bind, sat_block C, useN, Table.holds]
    exact Iff.rfl
  | makeR k l a =>
    refine ⟨[C.A a, C.W w],
      both (pay i (var 2)) (exH (var 0) (var 2) fun f => exF (var 2) fun y => useR k l (var 2) y
        (mapA (var 0) (var 2) f (var 1))),fun v => ?_⟩
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
      sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapF, mapA,
      real, isW, isH, isR, isF, pay, authR, allW, allH, allR, exH, exF, C.mapF, C.mapA, C.real,
      C.isW, C.isH, C.isR, C.isF, C.pay, C.authR, C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff,
      C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, sat_given, present, sat_bind,
      sat_block C, useR, Table.holds]
    exact Iff.rfl
  | gate p t a =>
    refine ⟨[C.A a, C.T t, C.W w],
      both (pay i (var 3)) (exH (var 0) (var 3) fun f => either (vote p (var 3) (mapT (var 0) (var
        3) f (var 1)) (mapA (var 0) (var 3) f (var 2))) (challenge p (var 3) (mapT (var 0)
        (var 3) f (var 1)) (mapA (var 0) (var 3) f (var 2)))),fun v => ?_⟩
    cases p
    all_goals try cases ‹Kind›
    all_goals simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
      sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapA, mapT,
      number, real, isN, isH, isR, pay, vote, exN, exH, exR, C.mapA, C.mapT, C.number, C.real,
      C.isN, C.isH, C.isR, C.pay, C.vote, C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff,
      C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, sat_given, present, sat_bind,
      sat_block C, challenge, Table.holds, Table.challenge]
  | member l x a =>
    refine ⟨[C.A a, C.R x, C.W w],
      both (pay i (var 3)) (exH (var 0) (var 3) fun f => either (mem (var 3) (readN 0 (var 3) (mapA
        (var 0) (var 3) f (var 2))) (mapR (var 0) (var 3) f (var 1))) (block 0 l (var 3)
        (mapA (var 0) (var 3) f (var 2)))),fun v => ?_⟩
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
      sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapR, mapA,
      readN, isH, pay, mem, exH, C.mapR, C.mapA, C.readN, C.isH, C.pay, C.mem, C.injW.eq_iff,
      C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff,
      sat_given, present, sat_bind, sat_block C, block, Table.holds]
  | element k l y a =>
    refine ⟨[C.A a, C.F y, C.W w],
      both (pay i (var 3)) (exH (var 0) (var 3) fun f => either (elem (var 3) (readR 0 (var 3)
        (mapA (var 0) (var 3) f (var 2))) (mapF (var 0) (var 3) f (var 1))) (block k l (var
        3) (mapA (var 0) (var 3) f (var 2)))),fun v => ?_⟩
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
      sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapF, mapA,
      readR, isH, pay, elem, exH, C.mapF, C.mapA, C.readR, C.isH, C.pay, C.elem, C.injW.eq_iff,
      C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff,
      sat_given, present, sat_bind, sat_block C, block, Table.holds]
  | failure x =>
    refine ⟨[C.R x, C.W w],
      both (pay i (var 2)) (exH (var 0) (var 2) fun f => no (step (var 2) (mapR (var 0) (var 2) f
        (var 1)))),fun v => ?_⟩
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
      sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, succ, mapR,
      isW, isN, isH, pay, mem, allN, exW, exH, C.succ, C.mapR, C.isW, C.isN, C.isH, C.pay, C.mem,
      C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff,
      C.injT.eq_iff, sat_given, present, sat_bind, sat_block C, step, Table.holds]
    exact Iff.rfl
  | through x n =>
    refine ⟨[C.N n, C.R x, C.W w],
      both (pay i (var 3)) (exH (var 0) (var 3) fun f => mem (var 3) (var 2) (mapR (var 0) (var 3)
        f (var 1))),fun v => ?_⟩
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
      sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, mapR, isH,
      pay, mem, exH, C.mapR, C.isH, C.pay, C.mem, C.injW.eq_iff, C.injN.eq_iff, C.injH.eq_iff,
      C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff, sat_given, present, sat_bind,
      sat_block C, Table.holds]
  | back n =>
    refine ⟨[C.N n, C.W w],
      both (pay i (var 2)) (exH (var 0) (var 2) fun f => exN fun j => both (mem (var 2) j (flag
        (var 2))) (chi j (var 1))),fun v => ?_⟩
    simp only [sat_both, sat_no, sat_yes, sat_bad, sat_imp, sat_iff, sat_either, sat_eq, sat_all, sat_ex,
      sat_test, val_op, val_blank, val_var, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, all_guard, ex_guard, flag, isN,
      isH, chi, pay, mem, exN, exH, C.flag, C.isN, C.isH, C.chi, C.pay, C.mem, C.injW.eq_iff,
      C.injN.eq_iff, C.injH.eq_iff, C.injR.eq_iff, C.injF.eq_iff, C.injA.eq_iff, C.injT.eq_iff,
      sat_given, present, sat_bind, sat_block C, Table.holds]
end FO
end R5NewSyntax
