import R5NewSyntaxDecode

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
namespace R5NewSyntax
open GapStudy.ThreeSort GapStudy.Refutation R5NewStation

def Term.up : Term → Term
  | .var i => .var (i+1)
  | .app k a b c d e => .app k a.up b.up c.up d.up e.up

theorem Term.eval_up {M : Model} (d z : M.U) (a : List M.U) (t : Term) :
    t.up.eval M d (z::a) = t.eval M d a := by
  induction t <;> simp only [up,eval,List.getD_cons_succ, *]

namespace FO
variable {M : Model} {D : Table} (C : Chart M D)

/-- 把两个参数的当前值压栈。体内深度变化不影响原来两个项的值。 -/
def bind (x y : E) (p : E → E → P) : P := fun j =>
  .all (.neg (.and (.eq (.var 0) (y j).up) (.neg
    (.all (.neg (.and (.eq (.var 0) (x j).up.up) (.neg (p (var (j+1)) (var j) (j+2)))))))))

def stacked (p : E → E → P) : P := fun j => p (var (j-1)) (var (j-2)) j

theorem sat_bind (d : M.U) (a : List M.U) (x y : E) (p : E → E → P) :
    sat d a (bind x y p) ↔ sat d (val d a x :: val d a y :: a) (stacked p) := by
  unfold stacked
  simp only [sat,bind,Sentence.holds,Term.eval,List.getD_cons_zero,Term.eval_up,not_and,not_not,
    forall_eq, List.length_cons,val]
  exact Iff.rfl

def blockBody : ℕ → Low → E → E → P
  | 0, l, w, a => exT w fun t => both (mark (Gate.matrix l).depth w t a) (vote (Gate.matrix l) w t a)
  | k+1, l, w, a => exF w fun y => bind w (fam w a y) (blockBody k l)

def block (k : ℕ) (l : Low) (w a : E) := bind w a (blockBody k l)

theorem sat_block (k : ℕ) (l : Low) (w : D.S.W) (a : D.A.D w) (b : List M.U) :
    sat C.d (C.W w :: C.A a :: b) (stacked (blockBody k l)) ↔ D.block k l a := by
  change sat C.d (C.W w :: C.A a :: b) (blockBody k l (var (b.length+1)) (var b.length)) ↔ _
  induction k generalizing a b with
  | zero =>
    simp only [blockBody,exT,ex_guard,sat_ex,sat_both,isT,mark,vote,sat_test,val_var,List.length_cons,
      Nat.add_sub_add_left,Nat.reduceSub,Nat.add_sub_cancel_left,Nat.add_assoc,Nat.reduceAdd,Nat.add_sub_add_right,Nat.sub_self,val_blank,List.getD_cons_zero,List.getD_cons_succ,
      C.isT,C.mark,C.vote]
    exact Iff.rfl
  | succ k ih =>
    simp only [blockBody,exF,ex_guard,sat_ex,sat_both,isF,fam,val_op,sat_test,val_var,List.length_cons,
      Nat.add_sub_add_left,Nat.reduceSub,Nat.add_sub_cancel_left,Nat.add_assoc,Nat.reduceAdd,Nat.add_sub_add_right,Nat.sub_self,val_blank,List.getD_cons_zero,List.getD_cons_succ,
      C.isF,C.fam,sat_bind,ih]
    exact exists_congr fun y => ih (D.fam a y) (C.F y :: C.W w :: C.A a :: b)
end FO
end R5NewSyntax
