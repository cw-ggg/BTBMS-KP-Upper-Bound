import R5PosClosureChain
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

def body (r : ℕ) (k : Expr) (m : ℕ) := (frame r .nil).snoc (bunch r k m)

theorem body_eq (q r : ℕ) (k : Expr) (m : ℕ) (a : Expr) :
    (ctrl q a).append (body r k m) = pack q r k m a := by
  simp only [body,pack,frame,Expr.append_snoc,Expr.append_nil]

theorem reach (p : Solid b) (l : a.columns.length+1 = slot j)
    (pre : (pack (slot i) (slot j) k m a).columns <+: b.columns) (g : Generated (mark (slot j) b)) :
    ∃ u v, b.columns <+: u.columns ∧ Solid u ∧ u.columns.length+1=slot v ∧ j ≤ v ∧
      Path (pack (slot i) (slot v) k m u) (mark (slot j) b) := by
  rw [←body_eq,Expr.columns_append] at pre
  obtain ⟨z,e⟩ := pre
  let y := Expr.ofColumns z
  let x := (body (slot j) k m).append y
  have h : b = (Zeta.control i a).append x := by
    apply cols_inj
    rw [←e,Expr.columns_append,show x=_ from rfl,Expr.columns_append,show y=_ from rfl,
      TBMSY.Band.list_columns,List.append_assoc];rfl
  let r := slot j
  let u := Limit.chunk i r x b
  have fx : Full x := by
    intro c m
    obtain ⟨t,h0,live⟩ := p
    apply live
    have q := congrArg Expr.columns (h0.symm.trans h)
    rw [Expr.columns_append,Expr.columns_append] at q
    have t0 := congrArg List.tail q
    change t.columns = _ at t0
    rw [t0,List.tail_append_of_ne_nil (by simp [Zeta.control,Expr.columns])]
    exact List.mem_append_right _ m
  have len : u.columns.length+1 = r + 2*(x.columns.length+1) := by
    unfold u;rw [Limit.chunk,h,Expr.columns_append,List.length_append,raise_len,Zeta.control,Expr.columns,
      List.length_append,List.length_singleton,Expr.columns_append,List.length_append,Zeta.control,Expr.columns,
      List.length_append,List.length_singleton,l];unfold r;omega
  let v := j+(x.columns.length+1)
  refine ⟨u,v,?_,Limit.chunk_solid p fx _ _,by unfold v;unfold r slot at *;omega,by unfold v;omega,?_⟩
  · unfold u;rw [Limit.chunk,Expr.columns_append];exact (List.prefix_append ..).trans (List.prefix_append ..)
  have s := Limit.two (i:=i) a x l
  dsimp only at s
  rw [←h] at s
  apply Relation.ReflTransGen.tail _ (show Raw.Step _ (mark (slot j) b) from ⟨by simp [mark],2,s⟩)
  apply R4Prefix.columns (hit g s)
  rw [←body_eq,Expr.columns_append,Expr.columns_append,raised_columns,show x=_ from rfl,
    Expr.columns_append,List.map_append,←raised_columns]
  have eq (d : ℕ) : raise (slot j) d (body (slot j) k m) = body (slot j+d) k m := by
    rw [body,raise,moved,shift_frame _ _ (by unfold slot;omega) le_rfl,raise];rfl
  rw [eq,←Expr.columns_append (body (slot j) k m) y,show slot j+2*(((body (slot j) k m).append y).columns.length+1)=slot v by unfold v x slot;omega,
    ←List.append_assoc]
  exact List.prefix_append ..

#print axioms reach
end R5Pos.Closure
