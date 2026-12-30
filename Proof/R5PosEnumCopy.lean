import R5PosEnumAddress
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
noncomputable section
namespace R5Pos.Enum
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep Zeta
open scoped Ordinal
variable {F : Base}
variable {x a b y h : Expr} {c : Column} {n v i j k : ℕ} {w : GlobalWO} {θ : Ordinal.{0}}

open Fork (handle token chunk chunk_solid two)
open Diag (ctrl)

theorem solid_cap (i : ℕ) (s : Solid b) : Solid (Fork.cap i b) := by
  obtain ⟨x,e,t⟩ := Iter.pair_solid s
  change ctrl 1 b = _ at e
  refine ⟨x.snoc (head (slot i) (token (slot i+1))),by rw [Fork.cap,e,Expr.append_snoc],?_⟩
  intro c m
  rcases List.mem_append.mp m with u|u
  · exact t _ u
  obtain rfl := List.mem_singleton.mp u;simp [head]

theorem reach2 {d e0 : Column} (p : Solid b) (l : a.columns.length+1 = slot j)
    (pre : (((ctrl 1 a).snoc d).snoc e0).columns <+: b.columns) (g : Generated (mark (slot j) b)) :
    ∃ u, b.columns <+: u.columns ∧ Solid u ∧ u.columns.length = (u.columns.length/2)*2 ∧
    Path (((ctrl 1 u).snoc (raiseColumn (slot j) (u.columns.length+1-slot j) d)).snoc
      (raiseColumn (slot j) (u.columns.length+1-slot j) e0)) (mark (slot j) b) := by
  obtain ⟨z,e⟩ := pre
  let y := Expr.ofColumns z
  let x := ((single d).snoc e0).append y
  have h : b = (ctrl 1 a).append x := by
    apply cols_inj
    rw [←e,Expr.columns,Expr.columns,Expr.columns_append,show x=_ from rfl,Expr.columns_append,show y=_ from rfl,
      TBMSY.Band.list_columns,List.append_assoc,List.append_assoc];rfl
  let r := slot j
  let u := chunk r x b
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
    unfold u;rw [chunk,h,Expr.columns_append,List.length_append,raise_len,ctrl,Expr.columns,
      List.length_append,List.length_singleton,Expr.columns_append,List.length_append,ctrl,Expr.columns,
      List.length_append,List.length_singleton,l];unfold r;omega
  refine ⟨u,?_,chunk_solid p fx _,?_,?_⟩
  · unfold u;rw [chunk,Expr.columns_append];exact (List.prefix_append ..).trans (List.prefix_append ..)
  · unfold r slot at len;omega
  have s := two a x l
  dsimp only at s
  rw [←h] at s
  apply Relation.ReflTransGen.tail _ (show Raw.Step _ (mark (slot j) b) from ⟨by simp [mark],2,s⟩)
  apply R4Prefix.columns (hit g s)
  change _ <+: ((ctrl 1 u).append _).columns
  rw [Expr.columns,Expr.columns_append,raised_columns,show x=_ from rfl,Expr.columns_append,List.map_append,
    len,show r + 2*(x.columns.length+1) - slot j = 2*(x.columns.length+1) by unfold r;omega]
  rw [Expr.columns,List.append_assoc,←List.append_assoc (ctrl 1 u).columns (List.map _ _),show ((single d).snoc e0).columns ++ y.columns = x.columns by rw [show x=((single d).snoc e0).append y from rfl,Expr.columns_append]];exact List.prefix_append ..

theorem shift_cap (p : Solid b) (l : a.columns.length+1=slot i)
    (pre : (Fork.cap i a).columns <+: b.columns) (g : Generated (mark (slot i) b)) :
    ∃ u j, b.columns <+: u.columns ∧ Solid u ∧ u.columns.length+1 = slot j ∧
      Path (Fork.cap j u) (mark (slot i) b) := by
  obtain ⟨u,t,f,r,v⟩ := Fork.reach p l pre g
  have h := pre.length_le.trans t.length_le
  simp only [Fork.cap,ctrl,Expr.columns,List.length_append,List.length_singleton] at h
  let j := u.columns.length/2-1
  have len : u.columns.length+1=slot j := by unfold j;unfold slot at *;omega
  refine ⟨u,j,t,f,len,?_⟩
  rw [len] at v
  simp [head,token,single,raiseColumn,raise,bump,show 1 < slot i by unfold slot;omega,
    show slot i+(slot j-slot i)=slot j by omega,show slot i+1+(slot j-slot i)=slot j+1 by omega] at v
  exact v

theorem shift_seed (p : Solid b) (pre : (seed n).columns <+: b.columns) (g : Generated (mark 3 b)) :
    ∃ u j, b.columns <+: u.columns ∧ Solid u ∧ u.columns.length+1 = slot j ∧
      Path (double j (Fork.cap j u)) (mark 3 b) := by
  obtain ⟨u,t,f,r,v⟩ := reach2 (j:=0) (a:=Diag.base n) (d:=head 3 (token 4)) (e0:=pile 3 2) p rfl pre g
  have h : 5 ≤ u.columns.length := pre.length_le.trans t.length_le
  let j := u.columns.length/2-1
  have len : u.columns.length+1=slot j := by unfold j slot;omega
  refine ⟨u,j,t,f,len,?_⟩
  rw [len,show slot 0 = 3 from rfl,shift_pile] at v
  simp [head,token,single,raiseColumn,raise,bump,
    show 3+(slot j-3)=slot j by omega,show 4+(slot j-3)=slot j+1 by omega] at v
  exact v

#print axioms shift_seed
end R5Pos.Enum
