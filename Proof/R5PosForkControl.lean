import R5PosForkEnum
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace R5Pos.Fork
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep Zeta
open scoped Ordinal
open OrdinalBridge.TbmsLower.Beyond (diag diag_normal gamma gamma_eq enumerator)
variable {n : ℕ} {α : Ordinal.{0}}

theorem token_mark (n : ℕ) : Generated (mark 4 (handle n)) := by
  let h := stair 2 (n+2)
  let a := pair (one.snoc (head 1 h))
  let c := (head 4 .nil).snoc 1 .nil
  have l : Raw.fs (Iter.base h (mark 5 (token 4))) 1 = some (Iter.base h ((token 4).snoc c)) := by
    simp [Raw.fs,Iter.base,c,token,single,head,pair,mark,run,one,locate,splice,Expr.columns,retain,Column.entries,loop,prepend,
      replace,fixedCol,raise,Expr.ofColumns,Column.ofEntries]
  have r := hit (extended n) l
  have g : Generated (Iter.base h (mark 4 (token 4))) := generated r (Archive.atom r
    (.inside (.heads (by simp [head]) (by simp [c,Column.entries,head]))))
  have s : Raw.fs (Iter.base h (mark 4 (token 4))) 1 = some (a.snoc ((head 3 (token 4)).snoc 3 (token 4))) := rfl
  have t := hit g s
  have u : Generated (a.snoc ((head 3 (token 4)).snoc 3 .nil)) := generated t
    (Archive.atom t (.inside (.columns List.nil_prefix)))
  have m : Raw.fs (a.snoc ((head 3 (token 4)).snoc 3 .nil)) 2 =
      some ((Iter.base h (token 4)).snoc (head 4 (token 5))) := by
    simp [Raw.fs,Iter.base,a,token,single,head,pair,run,one,locate,splice,Expr.columns,retain,Column.entries,loop,prepend,
      replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries,raised,TBMS.Native.cmp,
      expr_comparators,lexRun]
  have y := hit u m
  exact generated y (Archive.atom y (.inside (.columns List.nil_prefix)))

def top (n : ℕ) := Zeta.control 0 (handle n)

theorem high (n : ℕ) : Generated ((top n).snoc (head 5 (token 6))) := by
  let h := stair 2 (n+2)
  have r : Raw.fs (mark 4 (handle n)) 1 = some ((handle n).snoc (head 3 (token 5))) := by
    simp [Raw.fs,handle,Iter.base,token,single,head,pair,mark,run,one,locate,splice,Expr.columns,retain,Column.entries,loop,prepend,
      replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries]
  have a := hit (token_mark n) r
  have g : Generated ((handle n).snoc (head 3 (stair 5 1))) := generated a (Archive.atom a
    (.inside (.heads (by simp) (by simp [Column.entries,head,stair]))))
  have t : Raw.fs ((handle n).snoc (head 3 (stair 5 1))) 1 =
      some ((handle n).snoc ((head 3 .nil).snoc 3 .nil)) := rfl
  have e : Raw.fs ((Iter.base h (token 4)).snoc ((head 3 .nil).snoc 3 .nil)) 1 =
      some (((Iter.base h (token 4)).snoc ((head 3 .nil).snoc 1 .nil)).snoc (head 5 (token 6))) := by
    simp [Raw.fs,Iter.base,token,single,head,pair,run,one,locate,splice,Expr.columns,retain,Column.entries,loop,prepend,
      replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries,raised,TBMS.Native.cmp,
      expr_comparators,lexRun]
  exact hit (hit g t) e

theorem generated_top (n : ℕ) : Generated (top n) :=
  generated (high n) (R4Prefix.columns (high n) (List.prefix_append ..))

theorem solid_handle (n : ℕ) : Solid (handle n) := by
  refine ⟨((single (head 1 (stair 2 (n+2)))).snoc ((head 1 .nil).snoc 1 .nil)).snoc (head 3 (token 4)),rfl,?_⟩
  simp [Full,Expr.columns,single,head]

theorem top_fixed (w : GlobalWO) (z : BTBMS.Std) (e : enc z.val = top n) :
    enumerator (rk w z) = rk w z := fixed_enum (k:=0) w (List.prefix_refl _) (solid_handle n) rfl z e

theorem enum_cofinal (w : GlobalWO) (h : α < B w) :
    ∃ (n : ℕ) (z : BTBMS.Std), enc z.val = top n ∧ α < rk w z ∧
      enumerator (rk w z) = rk w z ∧ rk w z < B w := by
  letI := w
  obtain ⟨n,x,e,l,_,_⟩ := Fork.cofinal w h
  obtain ⟨u,g,t⟩ := (generated_iff _).mp (generated_top n)
  let y : BTBMS.Std := ⟨u,g⟩
  refine ⟨n,y,t,?_,top_fixed w y t,Ordinal.typein_lt_type _ y⟩
  apply l.trans_le
  apply path_le;apply R4Prefix.columns (generated_of_std y.property)
  rw [show enc y.val = top n from t,e];exact List.prefix_append ..

theorem enum_closed (w : GlobalWO) (h : α < B w) : enumerator α < B w := by
  obtain ⟨_,_,_,l,f,u⟩ := enum_cofinal w h
  exact ((Fork.normal.strictMono l).trans_eq f).trans u

theorem enum_fixed (w : GlobalWO) : enumerator (B w) = B w := by
  have e : B w = ⨆ n : ℕ, rk w (point (n+1)) := by
    letI := w
    apply le_antisymm
    · apply le_of_forall_lt
      intro a ha
      obtain ⟨n,h⟩ := large w ha
      exact h.trans_le (Ordinal.le_iSup _ n)
    exact Ordinal.iSup_le (fun n => (Ordinal.typein_lt_type _ _).le)
  letI := w
  apply le_antisymm _ Fork.normal.strictMono.le_apply
  conv => lhs;rhs; rw [e]
  rw [Fork.normal.map_iSup Ordinal.bddAbove_of_small]
  exact Ordinal.iSup_le fun _ => (enum_closed w (Ordinal.typein_lt_type _ _)).le

open OrdinalBridge.TbmsLower.Beyond (gammaLimit)

theorem next_strict (w : GlobalWO) (h : α < B w) : Ordinal.nfp enumerator (Order.succ α) < B w := by
  obtain ⟨_,_,_,l,f,u⟩ := enum_cofinal w h
  exact (Ordinal.nfp_le_fp Fork.normal.monotone (Order.succ_le_iff.mpr l) f.le).trans_lt u

theorem gamma_iter (α : Ordinal.{0}) (m : ℕ) : gamma^[m] α ≤ enumerator (α+m) := by
  induction m with
  | zero => rw [Nat.cast_zero,add_zero];exact Fork.normal.strictMono.le_apply
  | succ m ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ,←add_assoc,gamma_eq,enumerator,Ordinal.deriv_add_one]
    exact Ordinal.nfp_monotone diag_normal.monotone (Order.succ_le_succ ih)

theorem gamma_limit (w : GlobalWO) (h : α < B w) : gammaLimit α < B w := by
  have u : ω < B w := by
    have p : 1 < B w := by simpa using Vertical.add_one w (Vertical.pos w)
    simpa using omega_power w p
  apply lt_of_le_of_lt _ (enum_closed w (principal w h u))
  exact Ordinal.iSup_le fun m => (gamma_iter α m).trans (Fork.normal.monotone
    (add_le_add_right (Ordinal.natCast_lt_omega0 m).le α))

#print axioms top_fixed
#print axioms enum_closed
#print axioms enum_fixed
#print axioms next_strict
#print axioms gamma_limit
end R5Pos.Fork
