import R5PosLimitEnum
/-! 下标 2 重复两次复制块，第二个新根之前必有偶数列。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace R5Pos.Limit
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep Zeta
open scoped Ordinal
open OrdinalBridge.TbmsLower (phi phi_normal phi_pos_eq lower)
variable {x a b y h : Expr} {c : Column} {n v i j k : ℕ} {w : GlobalWO} {θ : Ordinal.{0}}

def chunk (i : ℕ) (r : ℕ) (x a : Expr) := (Zeta.control i a).append (raise r (x.columns.length+1) x)

theorem two (a x : Expr) (l : a.columns.length+1 = slot j) :
    let b := (Zeta.control i a).append x
    let d := chunk i (slot j) x b
    Raw.fs (mark (slot j) b) 2 = some ((Zeta.control i d).append (raise (slot j) (2*(x.columns.length+1)) x)) := by
  let r := slot j
  let c := (head (slot i) .nil).snoc 1 .nil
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
  simp [chunk,Zeta.control,Expr.columns_append,Expr.columns,TBMSY.Band.list_columns,b,c,r,head]

theorem chunk_solid (s : Solid b) (f : Full x) (r i : ℕ) : Solid (chunk i r x b) := by
  have p : Solid (Zeta.control i b) := (row_props (i:=i) s 1).1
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


def high (i : ℕ) (a : Expr) := (Zeta.control i a).snoc (head (a.columns.length+1) (stair (a.columns.length+2) 1))

theorem reach {d : Column} (p : Solid b) (l : a.columns.length+1 = slot j)
    (pre : ((Zeta.control i a).snoc d).columns <+: b.columns) (g : Generated (mark (slot j) b)) :
    ∃ u, b.columns <+: u.columns ∧ Solid u ∧ u.columns.length = (u.columns.length/2)*2 ∧
    Path ((Zeta.control i u).snoc (raiseColumn (slot j) (u.columns.length+1-slot j) d)) (mark (slot j) b) := by
  obtain ⟨z,e⟩ := pre
  let y := Expr.ofColumns z
  let x := (single d).append y
  have h : b = (Zeta.control i a).append x := by
    apply cols_inj
    rw [←e,Expr.columns,Expr.columns_append,show x=_ from rfl,Expr.columns_append,show y=_ from rfl,
      TBMSY.Band.list_columns,List.append_assoc];rfl
  let r := slot j
  let u := chunk i r x b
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
    unfold u;rw [chunk,h,Expr.columns_append,List.length_append,raise_len,Zeta.control,Expr.columns,
      List.length_append,List.length_singleton,Expr.columns_append,List.length_append,Zeta.control,Expr.columns,
      List.length_append,List.length_singleton,l];unfold r;omega
  refine ⟨u,?_,chunk_solid p fx _ _,?_,?_⟩
  · unfold u;rw [chunk,Expr.columns_append];exact (List.prefix_append ..).trans (List.prefix_append ..)
  · unfold r slot at len;omega
  have s := two (i:=i) a x l
  dsimp only at s
  rw [←h] at s
  apply Relation.ReflTransGen.tail _ (show Raw.Step _ (mark (slot j) b) from ⟨by simp [mark],2,s⟩)
  apply R4Prefix.columns (hit g s)
  change _ <+: ((Zeta.control i u).append _).columns
  rw [Expr.columns,Expr.columns_append,raised_columns,show x=_ from rfl,Expr.columns_append,List.map_append,
    len,show r + 2*(x.columns.length+1) - slot j = 2*(x.columns.length+1) by unfold r;omega]
  rw [←List.append_assoc,show (single d).columns ++ y.columns = x.columns by rw [show x=(single d).append y from rfl,Expr.columns_append]];exact List.prefix_append ..

theorem reach_high (p : Solid b) (l : a.columns.length+1 = slot j)
    (pre : (high i a).columns <+: b.columns) (g : Generated (mark (slot j) b)) :
    ∃ u, b.columns <+: u.columns ∧ Solid u ∧ u.columns.length = (u.columns.length/2)*2 ∧
    Path (high i u) (mark (slot j) b) := by
  obtain ⟨u,t,s,r,v⟩ := reach p l pre g
  refine ⟨u,t,s,r,?_⟩
  have h := pre.length_le.trans t.length_le
  simp only [high,Zeta.control,Expr.columns,List.length_append,List.length_singleton] at h
  simp only [head,stair,raiseColumn,bump,raise,show ¬ a.columns.length+1 < slot j by omega,
    show ¬ a.columns.length+2 < slot j by omega,if_false,
    show a.columns.length+1+(u.columns.length+1-slot j)=u.columns.length+1 by omega,
    show a.columns.length+2+(u.columns.length+1-slot j)=u.columns.length+2 by omega] at v
  exact v

#print axioms reach_high
end R5Pos.Limit
