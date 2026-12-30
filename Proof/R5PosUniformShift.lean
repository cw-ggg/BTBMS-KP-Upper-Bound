import R5PosUniformJoin
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 18000
noncomputable section
namespace R5Pos.Uniform
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R5AdmissibleDomain Deep Zeta
open R4Validity hiding frame
open scoped Ordinal
open Diag (ctrl)
open Fork (handle token)
open Vertical (image shift app col)
open Enum (Lift Base)
open Closure (pack pad frame bunch frame_solid snoc_solid start child advance_path pad_solid pad_len pad_ext first reach price)
variable {x a b y h k : Expr} {c : Column} {m n v i j r q : ℕ} {w : GlobalWO} {θ α β : Ordinal.{0}}

open Enum (double)

def extended (r : ℕ) := (body r).snoc (pile r 2)

theorem double_eq (q j : ℕ) (a : Expr) :
    (ctrl q a).append (extended (slot j)) = double j (cap q j a) := by
  rw [double,extended,Expr.append_snoc,body_eq]

theorem shift_double (hq : Root q j) (p : Solid b) (l : a.columns.length+1 = slot j)
    (pre : (double j (cap q j a)).columns <+: b.columns) (g : Generated (mark (slot j) b)) :
    ∃ u v, b.columns <+: u.columns ∧ Solid u ∧ u.columns.length+1=slot v ∧ j ≤ v ∧
      Path (double v (cap q v u)) (mark (slot j) b) := by
  rw [←double_eq,Expr.columns_append] at pre
  obtain ⟨z,e⟩ := pre
  let y := Expr.ofColumns z
  let x := (extended (slot j)).append y
  have h : b = (ctrl q a).append x := by
    apply cols_inj
    rw [←e,Expr.columns_append,show x=_ from rfl,Expr.columns_append,show y=_ from rfl,
      TBMSY.Band.list_columns,List.append_assoc]
  let r := slot j
  let u := (ctrl q b).append (raise r (x.columns.length+1) x)
  have fx : Full x := by
    intro c m
    obtain ⟨t,h0,live⟩ := p
    apply live
    have q := congrArg Expr.columns (h0.symm.trans h)
    rw [Expr.columns_append,Expr.columns_append] at q
    have t0 := congrArg List.tail q
    change t.columns = _ at t0
    rw [t0,List.tail_append_of_ne_nil (by simp [ctrl,Expr.columns])]
    exact List.mem_append_right _ m
  have len : u.columns.length+1 = r + 2*(x.columns.length+1) := by
    unfold u;rw [h,Expr.columns_append,List.length_append,raise_len,ctrl,Expr.columns,
      List.length_append,List.length_singleton,Expr.columns_append,List.length_append,ctrl,Expr.columns,
      List.length_append,List.length_singleton,l];unfold r;omega
  let v := j+(x.columns.length+1)
  refine ⟨u,v,?_,by rcases hq with rfl|⟨i,rfl,_⟩;exact Fork.chunk_solid p fx _;exact Limit.chunk_solid p fx _ _,by unfold v;unfold r slot at *;omega,by unfold v;omega,?_⟩
  · unfold u;rw [Expr.columns_append];exact (List.prefix_append ..).trans (List.prefix_append ..)
  have s : Raw.fs (mark (slot j) ((ctrl q a).append x)) 2 =
      some ((ctrl q ((ctrl q ((ctrl q a).append x)).append (raise (slot j) (x.columns.length+1) x))).append
        (raise (slot j) (2*(x.columns.length+1)) x)) := by
    rcases hq with rfl|⟨i,rfl,_⟩
    · exact Fork.two a x l
    exact Limit.two a x l
  rw [←h] at s
  apply Relation.ReflTransGen.tail _ (show Raw.Step _ (mark (slot j) b) from ⟨by simp [mark],2,s⟩)
  apply R4Prefix.columns (hit g s)
  rw [←double_eq,Expr.columns_append,Expr.columns_append,raised_columns,show x=_ from rfl,
    Expr.columns_append,List.map_append,←raised_columns]
  have eq (d : ℕ) : raise (slot j) d (extended (slot j)) = extended (slot j+d) := by
    rw [extended,raise,body,raise,Closure.shift_frame _ _ (by unfold slot;omega) le_rfl,raise]
    simp [extended,body,pile,head,raiseColumn,token,single,raise,bump,show 1 < slot j by unfold slot;omega,show slot j+3+d=slot j+d+3 by omega]
  rw [eq,←Expr.columns_append (extended (slot j)) y,show slot j+2*(((extended (slot j)).append y).columns.length+1)=slot v by unfold v x slot;omega,
    ←List.append_assoc]
  exact List.prefix_append ..

#print axioms shift_double
end R5Pos.Uniform
