import R5PosIterSeed
/-! 指向双头列的单头给出两次双头扩展，因而不再依赖长度奇偶。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
namespace R5Pos.Iter
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep
open scoped Ordinal
open OneY.PairPTO
variable {x b y h : Expr} {c : Column} {n v : ℕ} {f : Focus}

theorem read_three (n : ℕ) (x : Expr) :
    let a := (source n).append x
    Raw.fs (mark 3 a) 1 = some (((pair a).snoc
        (head (a.columns.length+1) (raise 3 (a.columns.length-2) (stair 4 1)))).append
          (raise 3 (a.columns.length-2) x)) := by
  dsimp only
  let a := (source n).append x
  let f : Focus := ⟨3,a.columns.length+1,.nil,0,false⟩
  let q := (head 1 .nil).snoc 1 .nil
  let t := head 3 (stair 4 1)
  let b := mark 3 ((single t).append x)
  have ca : a.columns.length = 4+x.columns.length := by rw [show a = _ from rfl,Expr.columns_append,List.length_append];rfl
  have eq : Raw.fs (mark 3 a) 1 = some (replace 0 0 (loop f b q.entries 0 1) 0 (mark 3 a)) := by
    rw [mark,Raw.fs,head,run,locate,Nat.zero_add]
    change splice 0 _ f _ = _
    rw [splice,if_neg (by simp only [f,Expr.columns,List.length_append,List.length_singleton];omega)]
    have y : (a.snoc (head 3 .nil)).columns = .nil :: head 1 (stair 2 (n+2)) :: q :: b.columns := by
      simp [a,b,mark,source,base,pair,Expr.columns,Expr.columns_append,one,single,q,t]
    dsimp only [f]
    dsimp only [head] at y
    rw [y];simp only [List.drop_succ_cons,List.drop_zero,show Expr.ofColumns b.columns = b from cols_inj (TBMSY.Band.list_columns _)]
    simp [b,mark,Column.entries,retain,q,head]
  rw [eq,Option.some.injEq]
  apply cols_inj
  simp only [loop,prepend,f,b,mark,replace,fixed0,
    TBMSY.Band.list_columns,Column.entries,List.map_nil,List.nil_append,List.append_nil,
    Expr.columns_append,raised_columns,List.map_append,Expr.columns,single,List.map_cons]
  simp [a,t,q,pair,source,base,head,one,Expr.columns,Expr.columns_append,Column.entries,Column.ofEntries,
    raiseColumn,bump,raise];omega

theorem second (x : Expr) : Raw.fs (mark (x.columns.length+1) (pair x)) 1 = some (pair (pair x)) := by
  let r := x.columns.length+1
  let q := (head 1 .nil).snoc 1 .nil
  let a := pair x
  let f : Focus := ⟨r,r+1,.nil,0,false⟩
  have u : a.columns.length = r := by simp [a,r,pair,Expr.columns]
  have eq : Raw.fs (mark r a) 1 = some (replace 0 0 (loop f (single (head r .nil)) q.entries 0 1) 0 (mark r a)) := by
    rw [mark,Raw.fs,head,run,locate,Nat.zero_add,u]
    change splice 0 _ f _ = _
    rw [splice,if_neg (by simp only [f,Expr.columns,List.length_append,List.length_singleton,r];omega)]
    have y : (a.snoc (head r .nil)).columns = x.columns ++ [q,head r .nil] := by rw [Expr.columns,show a=pair x by rfl,pair,Expr.columns,List.append_assoc];rfl
    dsimp only [f,head] at *
    rw [y,Nat.sub_zero,show r-1=x.columns.length from rfl,List.getElem?_append_right le_rfl,List.drop_append,
      List.drop_eq_nil_of_le (by omega),show r-x.columns.length=1 by omega]
    simp [q,head,Column.entries,retain,Expr.ofColumns,single]
  rw [eq,Option.some.injEq];apply cols_inj
  simp [f,single,mark,loop,prepend,replace,fixedCol,fixed0,TBMSY.Band.list_columns,Column.entries,Column.ofEntries,
    q,head,raise,a,pair,Expr.columns]

theorem two (n : ℕ) (x : Expr) (g : Generated (mark 3 ((source n).append x))) :
    let a := (source n).append x
    Path (pair (pair a)) (mark 3 a) ∧ Path (pair a) (mark 3 a) := by
  let a := (source n).append x
  let r := a.columns.length+1
  let t := head r (raise 3 (a.columns.length-2) (stair 4 1))
  have u := read_three n x
  have y := hit g u
  have k : Path ((pair a).snoc t) (mark 3 a) :=
    (R4Prefix.columns y (by rw [Expr.columns_append];exact List.prefix_append ..)).tail ⟨by simp [mark],1,u⟩
  have z := generated g k
  have p : Path (mark r (pair a)) (mark 3 a) := (Archive.atom (y:=mark r (pair a)) z (.inside (.columns List.nil_prefix))).trans k
  exact ⟨(Relation.ReflTransGen.single (show Raw.Step (pair (pair a)) (mark r (pair a)) from
    ⟨by simp [mark],1,second a⟩)).trans p,(R4Prefix.columns z (List.prefix_append ..)).trans k⟩

theorem pair_solid (p : Solid x) : Solid (pair x) := by
  obtain ⟨u,e,s⟩ := p
  refine ⟨pair u,by rw [e,pair,pair,Expr.append_snoc],?_⟩
  intro c m
  rcases List.mem_append.mp m with l|l
  · exact s c l
  obtain rfl := List.mem_singleton.mp l;simp

theorem above_mono : Monotone epsilonAbove := fun _ _ l =>
  epsilonAbove_le (l.trans_lt (epsilonAbove_lt _)) (epsilonAbove_fixed _)

theorem marker (w : GlobalWO) (a z : BTBMS.Std) (p : Solid (enc a.val)) (pos : 0 < rk w a)
    (eq : enc a.val = (source n).append x) (u : enc z.val = mark 3 (enc a.val)) :
    epsilonAbove (rk w a) ≤ rk w z := by
  letI := w
  have gz := generated_of_std z.property
  have v := gz
  rw [u,eq] at v
  obtain ⟨r,s⟩ := two n x v
  rw [← eq,← u] at r s
  have j {k : ℕ} (b : BTBMS.Std) (l : rk w a ≤ rk w b) (m : Solid (enc b.val))
      (t : (enc b.val).columns.length = (k+1)*2) (q : Path (pair (enc b.val)) (enc z.val)) :
      epsilonAbove (rk w a) ≤ rk w z := by
    obtain ⟨y,e,i⟩ := pair_bound w b m (pos.trans_le l) t (generated gz q)
    exact (above_mono l).trans (i.trans (path_le w _ _ (by rw [e];exact q)))
  have len : (enc a.val).columns.length = 4 + x.columns.length := by rw [eq,Expr.columns_append,List.length_append];rfl
  by_cases h : (enc a.val).columns.length % 2 = 0
  · exact j (k:=(enc a.val).columns.length / 2 - 1) a le_rfl p (by omega) s
  obtain ⟨b,g,e⟩ := (generated_iff _).mp (generated gz s)
  let y : BTBMS.Std := ⟨b,g⟩
  have ey : enc y.val = pair (enc a.val) := e
  have l : rk w a ≤ rk w y := by
    apply path_le;apply R4Prefix.columns (generated_of_std y.property)
    rw [ey,pair,Expr.columns];exact List.prefix_append ..
  exact j (k:=(enc a.val).columns.length / 2) y l (by rw [ey];exact pair_solid p)
    (by rw [ey,pair,Expr.columns,List.length_append,List.length_singleton];omega) (by rw [ey];exact r)

#print axioms marker
end R5Pos.Iter
