import R5PosForkInitial
/-! 第三列回读两次，保留第四列高度的根 1。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace R5Pos.Fork
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep Zeta
open scoped Ordinal
open OrdinalBridge.TbmsLower (phi phi_normal phi_pos_eq lower)
variable {x a b y h : Expr} {c : Column} {n v i j k : ℕ} {w : GlobalWO} {θ : Ordinal.{0}}

open Diag (ctrl)

def chunk (r : ℕ) (x a : Expr) := (ctrl 1 a).append (raise r (x.columns.length+1) x)

theorem two (a x : Expr) (l : a.columns.length+1 = slot j) :
    let b := (ctrl 1 a).append x
    let d := chunk (slot j) x b
    Raw.fs (mark (slot j) b) 2 = some ((ctrl 1 d).append (raise (slot j) (2*(x.columns.length+1)) x)) := by
  let r := slot j
  let c := (head 1 .nil).snoc 1 .nil
  let b := (a.snoc c).append x
  let t := x.snoc (head r .nil)
  have q : (mark r b).columns = a.columns ++ c :: t.columns := by
    rw [mark,show b=_ from rfl,←Expr.append_snoc,Expr.columns_append,Expr.columns,List.append_assoc];rfl
  have z : b.columns.length = r + x.columns.length := by
    rw [show b=_ from rfl,Expr.columns_append,List.length_append,Expr.columns,List.length_append,List.length_singleton,l]
  dsimp only
  change Raw.fs (mark r b) 2 = _
  rw [mark,head,Raw.fs,run,locate,Nat.zero_add,z]
  change splice 0 (mark r b) ⟨r,_,.nil,0,false⟩ 2 = _
  change a.columns.length+1 = r at l
  rw [splice,if_neg (by simp only [mark,Expr.columns,List.length_append,List.length_singleton];omega)]
  dsimp only
  rw [q,Nat.sub_zero,show r-1=a.columns.length by omega,List.getElem?_append_right le_rfl,List.drop_append,
    List.drop_eq_nil_of_le (by omega),show r-a.columns.length=1 by omega,List.nil_append,List.drop_succ_cons,
    List.drop_zero,show Expr.ofColumns t.columns = t from cols_inj (TBMSY.Band.list_columns _),
    show r+x.columns.length+1-r=x.columns.length+1 by omega]
  simp [c,head,Column.entries,retain,t,loop,prepend,raise,replace,Column.ofEntries,mark,TBMSY.Band.list_columns,
    show r+x.columns.length+1-r=x.columns.length+1 by omega,fixed0]
  apply cols_inj
  simp [chunk,ctrl,Expr.columns_append,Expr.columns,TBMSY.Band.list_columns,b,c,r,head]

theorem chunk_solid (s : Solid b) (f : Full x) (r : ℕ) : Solid (chunk r x b) := by
  have p : Solid (ctrl 1 b) := Iter.pair_solid s
  obtain ⟨a,e,u⟩ := p
  refine ⟨a.append (raise r (x.columns.length+1) x),?_,?_⟩
  · apply cols_inj
    rw [chunk,e,Expr.columns_append,Expr.columns_append,Expr.columns_append,List.append_assoc,Expr.columns_append]
  intro c m
  rw [Expr.columns_append] at m
  rcases List.mem_append.mp m with t|t
  · exact u c t
  rw [raised_columns] at t
  obtain ⟨d,m0,rfl⟩ := List.mem_map.mp t
  have ne := f d m0
  cases d <;> simp_all [raiseColumn]


theorem reach {d : Column} (p : Solid b) (l : a.columns.length+1 = slot j)
    (pre : ((ctrl 1 a).snoc d).columns <+: b.columns) (g : Generated (mark (slot j) b)) :
    ∃ u, b.columns <+: u.columns ∧ Solid u ∧ u.columns.length = (u.columns.length/2)*2 ∧
    Path ((ctrl 1 u).snoc (raiseColumn (slot j) (u.columns.length+1-slot j) d)) (mark (slot j) b) := by
  obtain ⟨z,e⟩ := pre
  let y := Expr.ofColumns z
  let x := (single d).append y
  have h : b = (ctrl 1 a).append x := by
    apply cols_inj
    rw [←e,Expr.columns,Expr.columns_append,show x=_ from rfl,Expr.columns_append,show y=_ from rfl,
      TBMSY.Band.list_columns,List.append_assoc];rfl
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
  rw [←List.append_assoc,show (single d).columns ++ y.columns = x.columns by rw [show x=(single d).append y from rfl,Expr.columns_append]];exact List.prefix_append ..

theorem return_cap (p : Solid b) (pre : (handle n).columns <+: b.columns) (g : Generated (mark 3 b)) :
    ∃ u j, b.columns <+: u.columns ∧ Solid u ∧ u.columns.length+1 = slot j ∧ Path (cap j u) (mark 3 b) := by
  obtain ⟨u,t,s,r,v⟩ := reach (j:=0) (a:=Diag.base n) (d:=head 3 (token 4)) p rfl pre g
  have h : 4 ≤ u.columns.length := pre.length_le.trans t.length_le
  let j := u.columns.length/2-1
  have len : u.columns.length+1=slot j := by unfold j slot;omega
  refine ⟨u,j,t,s,len,?_⟩
  rw [len] at v
  simp [head,token,single,raiseColumn,raise,bump,show slot 0 = 3 from rfl,
    show 3+(slot j-3)=slot j by omega,show 4+(slot j-3)=slot j+1 by omega] at v
  exact v

#print axioms return_cap
end R5Pos.Fork
