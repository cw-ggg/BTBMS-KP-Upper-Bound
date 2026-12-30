import R5PosIterMove
/-! 为同阶种子构造四列前缀与普通展开路径。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
namespace R5Pos.Iter
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep
open scoped Ordinal
open OneY.PairPTO
variable {x b y h : Expr} {c : Column} {n v : ℕ} {f : Focus}
def base (h u : Expr) := (pair (one.snoc (head 1 h))).snoc (head 3 u)

theorem base_gen (n : ℕ) : Generated (base (stair 2 (n+1)) (raise 1 2 (stair 2 (n+1)))) := by
  let h := stair 2 (n+1)
  let a := one.snoc (head 1 h)
  have u := hit (seed_control (n+1)) (block_double h)
  have v : Generated (mark 2 a) := generated u (Archive.atom u (.inside (.columns List.nil_prefix)))
  have t := hit v (block_return h)
  have eq : raise 2 1 h = single (head 3 (raise 2 1 (stair 3 n))) := by rw [show h=stair _ _ by rfl,stair];rfl
  rw [eq] at t
  have q : Generated (a.snoc (head 1 (mark 3 .nil))) :=
    generated t (Archive.atom t (.inside (.inside (.columns List.nil_prefix))))
  let r := (head 1 .nil).snoc 1 .nil
  have b : Raw.fs (a.snoc (head 1 (mark 3 .nil))) 2 = some (a.snoc (r.snoc 1 .nil)) := rfl
  have e : Raw.fs (a.snoc (r.snoc 1 .nil)) 1 = some ((pair a).snoc (head 3 (raise 1 2 h))) := by
    simp [Raw.fs,a,head,pair,r,run,one,locate,splice,Expr.columns,retain,Column.entries,loop,prepend,
      replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries,raised]
  exact hit (hit q b) e

theorem fourth_mark (h : Expr) (g : Generated (base h (stair 4 2))) :
    Generated (mark 4 (base h (stair 4 1))) := by
  let a := pair (one.snoc (head 1 h))
  let r := head 4 .nil
  let F := fun i => base h (single (r.snoc i .nil))
  have f : Raw.fs (base h (stair 4 2)) 1 = some (F 4) := rfl
  have k : Raw.fs (F 4) 1 = some (F 3) := by
    simp [Raw.fs,base,F,r,single,head,pair,run,one,locate,splice,above,Expr.columns,retain,Column.entries,loop,prepend,
      replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries,raised,TBMS.Native.cmp,
      expr_comparators,lexRun,insertHigh]
  have e : Raw.fs (F 3) 1 = some (base h (mark 5 (single (r.snoc 1 .nil)))) := by
    simp [Raw.fs,base,F,r,single,head,pair,mark,run,one,locate,splice,above,Expr.columns,retain,Column.entries,loop,prepend,
      replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries,raised,TBMS.Native.cmp,
      expr_comparators,lexRun]
  have v := hit (hit (hit g f) k) e
  have q : Generated (F 1) := generated v (Archive.atom v (.inside (.columns (List.prefix_append ..))))
  have j : Raw.fs (F 1) 1 = some (base h ((((single r).snoc (head 5 (raise 1 4 h))).snoc
      ((head 5 .nil).snoc 5 .nil)).snoc (head 7 .nil))) := by
    simp [Raw.fs,base,F,r,single,head,pair,run,one,locate,splice,above,Expr.columns,retain,Column.entries,loop,prepend,
      replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries,raised]
  have b := hit q j
  have b0 : Generated (base h ((single r).snoc (head 5 (raise 1 4 h)))) := generated b
    (Archive.atom b (.inside (.columns ((List.prefix_append ..).trans (List.prefix_append ..)))))
  have z : Generated (base h (mark 5 (single r))) := generated b0 (Archive.atom b0 (.inside (.inside (.columns List.nil_prefix))))
  have l : Raw.fs (base h (mark 5 (single r))) 1 = some (base h (mark 4 (single r))) := by
    simp [Raw.fs,base,r,single,head,pair,mark,run,one,locate,splice,Expr.columns,retain,Column.entries,loop,prepend,
      replace,fixedCol,raise,Expr.ofColumns,Column.ofEntries]
  have s : Raw.fs (base h (mark 4 (single r))) 1 = some (a.snoc ((head 3 (single r)).snoc 3 (single r))) := rfl
  have t := hit (hit z l) s
  have u : Generated (a.snoc ((head 3 (single r)).snoc 3 .nil)) := generated t
    (Archive.atom t (.inside (.columns List.nil_prefix)))
  have m : Raw.fs (a.snoc ((head 3 (single r)).snoc 3 .nil)) 2 =
      some ((base h (single r)).snoc (head 4 (mark 5 .nil))) := by
    simp [Raw.fs,base,a,r,single,head,pair,mark,run,one,locate,splice,Expr.columns,retain,Column.entries,loop,prepend,
      replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries,raised,TBMS.Native.cmp,
      expr_comparators,lexRun]
  have y := hit u m
  exact generated y (Archive.atom y (.inside (.columns List.nil_prefix)))

def source (n : ℕ) := base (stair 2 (n+2)) (stair 4 1)

def controller (n : ℕ) := (source n).snoc ((head 3 .nil).snoc 1 .nil)

def guard (n : ℕ) := mark 5 (controller n)

theorem raised_guard (n : ℕ) : Generated ((controller n).snoc (head 5 (stair 6 1))) := by
  let h := stair 2 (n+2)
  have a := base_gen (n+1)
  have b : Generated (base h (stair 4 2)) :=
    generated a (Archive.atom a (.inside (.inside (.inside (.columns List.nil_prefix)))))
  have r : Raw.fs (mark 4 (base h (stair 4 1))) 1 = some ((base h (stair 4 1)).snoc (head 3 (stair 5 1))) := by
    simp [Raw.fs,base,head,pair,mark,run,one,locate,splice,Expr.columns,retain,Column.entries,loop,prepend,
      replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries,stair]
  have t : Raw.fs ((base h (stair 4 1)).snoc (head 3 (stair 5 1))) 1 =
      some ((base h (stair 4 1)).snoc ((head 3 .nil).snoc 3 .nil)) := rfl
  let u := stair 4 1
  have e : Raw.fs ((base h u).snoc ((head 3 .nil).snoc 3 .nil)) 1 =
      some (((base h u).snoc ((head 3 .nil).snoc 1 .nil)).snoc (head 5 (raise 3 2 u))) := by
    simp [Raw.fs,base,head,pair,run,one,locate,splice,Expr.columns,retain,Column.entries,loop,prepend,
      replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries,raised,TBMS.Native.cmp,
      expr_comparators,lexRun]
  have v := hit (hit (hit (fourth_mark h b) r) t) e
  exact v

theorem guard_gen (n : ℕ) : Generated (guard n) := by
  have v := raised_guard n
  exact generated v (Archive.atom v (.inside (.columns List.nil_prefix)))

theorem control_gen (n : ℕ) : Generated (controller n) := by
  have g := guard_gen n
  exact generated g (R4Prefix.columns g (List.prefix_append ..))

theorem initial (n : ℕ) : Generated (image (source n) (limitChild (n+3))) := by
  let h := stair 2 (n+2)
  let u := stair 4 1
  have t : Raw.fs ((base h u).snoc ((head 3 .nil).snoc 1 .nil)) 1 =
      some (((mark 3 (base h u)).snoc (head 5 (raise 1 4 h))).snoc
        ((head 5 .nil).snoc 5 .nil) |>.snoc (head 7 (raise 1 4 u))) := by
    simp [Raw.fs,base,head,pair,mark,run,one,locate,splice,Expr.columns,retain,Column.entries,loop,prepend,
      replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries,raised]
  have r := hit (control_gen n) t
  have s : Generated ((mark 3 (base h u)).snoc (head 5 (raise 1 4 h))) :=
    generated r (Archive.atom r (.columns ((List.prefix_append ..).trans (List.prefix_append ..))))
  have e (i k : ℕ) (p : 0 < i) : raise 1 4 (stair i k) = sh (sh (stair i k)) := by
    rw [sh,raise_add]
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      simp only [stair,raise,raiseColumn,bump,show ¬ i < 1 by omega,Nat.not_lt_zero,if_false,ih (i+1) (by omega)]
  rw [show raise 1 4 h = sh (sh h) from e 2 _ (by decide)] at s
  rw [image,limitChild,stair,Expr.append_snoc,Expr.append_nil,ds,sh,raise,Expr.append_snoc]
  exact s

#print axioms initial
end R5Pos.Iter
