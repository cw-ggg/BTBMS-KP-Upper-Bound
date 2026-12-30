import R5PosDiagInitial
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace R5Pos.Diag
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep Zeta Limit
open scoped Ordinal
open OrdinalBridge.TbmsLower (phi phi_normal phi_pos_eq lower)
variable {x a b y h : Expr} {c : Column} {m n v i j k r q : ℕ} {w : GlobalWO} {θ : Ordinal.{0}}

def seed (n : ℕ) := Iter.base (stair 2 (n+2)) (mark 5 (mark 4 .nil))

theorem big_std (n : ℕ) : Generated (stub n ((mark 4 .nil).snoc (head 5 (raise 1 4 (stair 2 (n+2)))))) := by
  let h := stair 2 (n+2)
  have a := Iter.base_gen (n+1)
  have g : Generated (Iter.base h (stair 4 2)) :=
    generated a (Archive.atom a (.inside (.inside (.inside (.columns List.nil_prefix)))))
  let r := head 4 .nil
  let F := fun i => Iter.base h (single (r.snoc i .nil))
  have f : Raw.fs (Iter.base h (stair 4 2)) 1 = some (F 4) := rfl
  have k : Raw.fs (F 4) 1 = some (F 3) := by
    simp [Raw.fs,Iter.base,F,r,single,head,pair,run,one,locate,splice,Raw.above,Expr.columns,retain,Column.entries,loop,prepend,
      replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries,raised,TBMS.Native.cmp,
      expr_comparators,lexRun,insertHigh]
  have e : Raw.fs (F 3) 1 = some (Iter.base h (mark 5 (single (r.snoc 1 .nil)))) := by
    simp [Raw.fs,Iter.base,F,r,single,head,pair,mark,run,one,locate,splice,Raw.above,Expr.columns,retain,Column.entries,loop,prepend,
      replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries,raised,TBMS.Native.cmp,
      expr_comparators,lexRun]
  have v := hit (hit (hit g f) k) e
  have q : Generated (F 1) := generated v (Archive.atom v (.inside (.columns (List.prefix_append ..))))
  have j : Raw.fs (F 1) 1 = some (Iter.base h ((((single r).snoc (head 5 (raise 1 4 h))).snoc
      ((head 5 .nil).snoc 5 .nil)).snoc (head 7 .nil))) := by
    simp [Raw.fs,Iter.base,F,r,single,head,pair,run,one,locate,splice,Raw.above,Expr.columns,retain,Column.entries,loop,prepend,
      replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries,raised]
  have b := hit q j
  have b0 : Generated (Iter.base h ((single r).snoc (head 5 (raise 1 4 h)))) := generated b
    (Archive.atom b (.inside (.columns ((List.prefix_append ..).trans (List.prefix_append ..)))))
  exact b0

theorem seed_std (n : ℕ) : Generated (Diag.seed n) :=
  generated (big_std n) (Archive.atom (big_std n) (.inside (.inside (.columns List.nil_prefix))))

theorem read (n m : ℕ) : Raw.fs (Diag.seed n) m = some (pack 1 3 (m+1) 1 (Diag.base n)) := by
  let f : Focus := ⟨5,6,.nil,0,false⟩
  let a := mark 5 .nil
  let h := mark 5 (mark 4 .nil)
  have u (j m : ℕ) : loop f a [(4,.nil)] j m = List.replicate m (head 4 .nil) := by
    induction m generalizing j with
    | zero => rfl
    | succ m ih =>
      rw [loop,prepend,if_neg (by simp [a,mark])]
      simp [f,a,mark,head,raise,replace,TBMSY.Band.list_columns,Expr.columns,Column.entries,
        Column.ofEntries,List.replicate_succ] at ih ⊢
      exact ih _
  have e : Raw.fs (Diag.seed n) m = some (Iter.base (stair 2 (n+2))
      (replace 0 0 (loop f a [(4,.nil)] 0 m) 0 h)) := by
    simp [seed,Iter.base,head,pair,mark,Raw.fs,run,one,locate,splice,Expr.columns,retain,Column.entries,
      Expr.ofColumns];rfl
  rw [e,u]
  have eq : replace 0 0 (List.replicate m (head 4 .nil)) 0 h = height 4 (m+1) := by
    apply cols_inj
    rw [hc,show h=mark _ _ from rfl,mark,replace,fixed0,TBMSY.Band.list_columns,List.replicate_succ];rfl
  rw [eq];rfl

theorem path (n k : ℕ) :
    Path (pack 3 5 (k+1) 1 (pack 1 3 (k+1) 1 (Diag.base n))) (Diag.seed n) := by
  have p : Path (pack 1 3 (k+2) 1 (Diag.base n)) (Diag.seed n) :=
    .single ⟨by simp [seed,Iter.base],_,Diag.read n (k+1)⟩
  have t : Path (pack 1 3 (k+1) 2 (Diag.base n)) (Diag.seed n) :=
    (Relation.ReflTransGen.single (show Raw.Step _ (pack 1 3 (k+2) 1 (Diag.base n)) from
      ⟨by simp [pack],1,Diag.start rfl 1 (k+1)⟩)).trans p
  exact (Diag.descend rfl (.inr (by omega)) (by decide) (generated (Diag.seed_std n) t)).trans t

theorem common (w : GlobalWO) (n : ℕ) (z : BTBMS.Std) (hz : enc z.val = Diag.seed n) (k : ℕ) :
    Ordinal.nfpFamily (lower (1+unit (k+1))) (Order.succ (rk w (point (n+2)))) ≤ rk w z := by
  apply bound (j:=1) (gain w k) (initial w n (k+1)) (bp (solid_row (n+1) 0) _ _ _ _) rfl (by decide) 0 z
    (by rw [hz];exact path n k)
  intro y _ _ p ey
  apply lower_bound w _ _ _ ey
  rw [show enc (point (n+2)).val = Diag.base n from enc_seed (n+3)]
  exact ((List.prefix_append ..).trans (List.prefix_append ..)).trans p

#print axioms common
end R5Pos.Diag
