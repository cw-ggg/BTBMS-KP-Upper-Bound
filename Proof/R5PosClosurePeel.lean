import R5PosClosureFrame
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 15000
noncomputable section
namespace R5Pos.Closure
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep Zeta
open scoped Ordinal
open Diag (ctrl)
open Fork (handle token)
open Vertical (image shift app col)
open Enum (Lift)
variable {x a b y h k : Expr} {c : Column} {m n v i j r q : ℕ} {w : GlobalWO} {θ α β : Ordinal.{0}}

theorem peel (l : a.columns.length+1 = r) (pr : 1 < r) (g : Generated k) (p : 2 ≤ m) (q : ℕ) :
    Raw.fs ((frame r (ctrl q a)).snoc ((bunch r k m).snoc r .nil)) 2 =
    some (frame (r+6) ((pad q r k m a).snoc (bunch (r+3) k m))) := by
  let d := bunch r k m
  let c := (head q .nil).snoc 1 .nil
  have z : retain r 3 c.entries d.entries = [] := by
    rw [show d=bunch r k m from rfl,be]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le p
    rw [Nat.add_comm,List.replicate_succ,List.replicate_succ]
    rcases Vertical.leading (generated_ok g) with rfl|⟨w,hw⟩
    · simp [c,head,Column.entries,retain,TBMS.Native.cmp,expr_comparators,image,TBMSY.Band.list_columns,Expr.columns,raise,lexRun]
    simp [c,head,Column.entries,retain,TBMS.Native.cmp,expr_comparators,Vertical.cols,hw,Expr.columns,raise,lexRun]
  let t := frame r (a.snoc c)
  let x := (frame r .nil).snoc (d.snoc r .nil)
  have col : (t.snoc (d.snoc r .nil)).columns = a.columns ++ c :: x.columns := by
    simp [t,x,frame,Expr.columns]
  have len : t.columns.length = r+2 := by simp [t,frame,Expr.columns,l]
  change Raw.fs (t.snoc (d.snoc r .nil)) 2 = _
  rw [Raw.fs,run,locate,Nat.zero_add,len]
  change splice 0 _ ⟨r,r+3,d,0,false⟩ 2 = _
  rw [splice,if_neg (by simp only [Expr.columns,List.length_append,List.length_singleton];omega)]
  dsimp only
  rw [col,Nat.sub_zero,show r-1=a.columns.length by omega,List.getElem?_append_right le_rfl,List.drop_append,
    List.drop_eq_nil_of_le (by omega),show r-a.columns.length=1 by omega,List.nil_append,List.drop_succ_cons,
    List.drop_zero,show Expr.ofColumns x.columns = x from cols_inj (TBMSY.Band.list_columns _)]
  have move (j : ℕ) : Column.ofEntries (d.entries.map (raised r j)) = bunch (r+j) k m := by
    rw [←raised_entries,show raiseColumn r j d = _ from moved r j k m]
    exact column_eq (entries_of_list _)
  simp only [Nat.add_sub_cancel_left,Nat.sub_self,List.getElem?_cons_zero,Option.getD_some,z]
  simp [x,loop,prepend,replace,move,fixed0,TBMSY.Band.list_columns,shift_frame _ _ pr le_rfl]
  apply cols_inj
  simp [TBMSY.Band.list_columns,Expr.columns,frame,raise,pad,pack,t,c,ctrl]

theorem advance (l : a.columns.length+1=r) (pr : 1 < r) (q : ℕ) (k : Expr) (m : ℕ) :
    ∃ y, Raw.fs ((pad q r k m a).snoc (pile r 2)) 1 = some y ∧
      (pack r (r+6) k m (pad q r k m a)).columns <+: y.columns := by
  let c := (head q .nil).snoc 1 .nil
  let x := frame (r+3) ((frame r .nil).snoc (bunch r k m))
  have e : (a.snoc c).append x = pad q r k m a := by
    simp [x,frame,Expr.append_snoc,Expr.append_nil,pad,pack,ctrl,c]
  have t := splice_one (c:=c) (d:=head r .nil) a x l [(1,.nil)] (by
    simp [c,head,Column.entries,retain,TBMS.Native.cmp,expr_comparators,Expr.columns,raise,lexRun])
  dsimp only at t
  rw [e,show x.columns.length+1=6 from rfl,show x=_ from rfl,shift_frame _ _ pr (by omega),
    raise,moved,shift_frame _ _ pr le_rfl,raise] at t
  refine ⟨_,t,?_⟩
  simp only [frame,Expr.append_snoc,Expr.append_nil]
  exact (List.prefix_append ..).trans (List.prefix_append ..)

#print axioms peel
#print axioms advance
end R5Pos.Closure
