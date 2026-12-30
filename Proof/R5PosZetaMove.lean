import R5PosIterWindow
/-! 任意奇数控制列的逐步搬移。控制列号和附加前缀长度独立。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
namespace R5Pos.Zeta
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep
open scoped Ordinal
variable {x b y h : Expr} {c : Column} {n v i k : ℕ}

def slot (i : ℕ) := i*2+3

def insert (i k : ℕ) (b x : Expr) := b.append (raise 0 ((i+1)*2) (dress (raise 0 (k*2) x)))

theorem lift_run (x : Expr) (nx : x ≠ .nil) (b y : Expr) (k n i : ℕ)
    (e : b.columns.length = k + (i+1)*2) (g : run k x n = some y) :
    Raw.fs (b.append (raise 0 ((i+1)*2) x)) n = some (b.append (raise 0 ((i+1)*2) y)) := by
  have u (j : ℕ) : raise 0 (j*2) x ≠ .nil ∧
      run (k+j*2) (raise 0 (j*2) x) n = some (raise 0 (j*2) y) := by
    induction j with
    | zero => rw [Nat.zero_mul,Nat.add_zero,fixed0,fixed0];exact ⟨nx,g⟩
    | succ j ih =>
      rw [Nat.succ_mul,←Tower.shift_twice,←Tower.shift_twice]
      have t := run_sh _ ih.1 .nil _ _ (k+(j*2+2)) _ (by rw [Expr.columns];simp [Nat.add_assoc]) ih.2
      rw [nil_app,nil_app] at t
      exact ⟨fun a => ih.1 ((sh_nil _).mp a),t⟩
  rw [Nat.succ_mul,←Tower.shift_twice,←Tower.shift_twice]
  exact run_sh _ (u i).1 _ _ _ 0 _ (by omega) (u i).2

theorem step (len : b.columns.length = k*2+(slot i+1)) (g : Generated (x.snoc (c.snoc v h)))
    (w : Raw.fs (x.snoc (c.snoc v h)) n = some y) :
    Raw.fs (insert i k b (x.snoc (c.snoc v h))) n = some (insert i k b y) := by
  let d := Expr.ofColumns (List.replicate (k*2+2) .nil)
  have l : d.columns.length = k*2+2 := by simp [d,TBMSY.Band.list_columns]
  have t := even_step (k:=k) (b:=d) (by omega) g w
  have fit := last_fits (ok_snoc.mp (generated_ok g)).2
  have pv : 0 < v := fit.1
  rw [insert,insert,raise,raiseColumn]
  rw [weave,weave,raise,raiseColumn] at t
  apply lift_run _ (by rw [ds];simp) _ _ (k*2+2) n i (by unfold slot at len;omega)
  apply Iter.remove l t (by simp [bump];omega)
  rw [raise_len,show k*2+x.columns.length+1=k*2+(0+x.columns.length+1) by omega]
  apply Iter.loc_floor _ _ _ (by omega)
  intro f p
  obtain ⟨s,T,u,_⟩ := found fit.2.2.2.2 p
  exact (last_fits (at_site u fit.2.2.2.2)).1

theorem empty (i k : ℕ) (b x : Expr) : insert i k b (x.snoc .nil) = mark (slot i) (insert i k b x) := by
  rw [insert,raise,raiseColumn,ds,raise,Expr.append_snoc]
  simp [mark,insert,dc,head,raiseColumn,bump,raise,slot];omega

theorem solid (i k : ℕ) (x : Expr) (s : Solid b) : Solid (insert i k b x) := by
  obtain ⟨h,rfl,u⟩ := s
  refine ⟨h.append (raise 0 ((i+1)*2) (dress (raise 0 (k*2) x))),?_,?_⟩
  · apply cols_inj
    rw [insert,Expr.columns_append,Expr.columns_append,Expr.columns_append,List.append_assoc,Expr.columns_append]
  intro c m
  rw [Expr.columns_append] at m
  rcases List.mem_append.mp m with t|t
  · exact u c t
  rw [raised_columns,dressed] at t
  obtain ⟨d,m0,rfl⟩ := List.mem_map.mp t
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp m0
  cases u <;> simp [dc,head,sc,raiseColumn]

def control (i : ℕ) (b : Expr) := b.snoc ((head (slot i) .nil).snoc 1 .nil)

theorem insert_columns {k : ℕ} (l : b.columns.length = k*2+(slot i+1)) (s : Solid x) :
    (insert i k b x).columns = b.columns ++ head (slot i) .nil ::
      x.columns.tail.map (raiseColumn 0 b.columns.length) := by
  obtain ⟨a,rfl,u⟩ := s
  have c : dress (raise 0 (k*2) (one.append a)) =
      (single (head 1 .nil)).append (sh (raise 0 (k*2) a)) := by
    apply cols_inj;rw [dressed,raised_columns,Expr.columns_append,List.map_append,List.map_append,
      ←raised_columns a,map_full u,Expr.columns_append,sh,raised_columns _ 0 2];rfl
  rw [insert,c,Expr.columns_append,raised_columns,Expr.columns_append,List.map_append,
    ←raised_columns (sh _),sh,raise_add,raise_add,raised_columns,Expr.columns_append,l,
    show k*2+(2+(i+1)*2)=k*2+(slot i+1) by unfold slot;omega]
  simp [single,head,one,Expr.columns,raiseColumn,bump,raise,slot];omega

noncomputable def copies (i : ℕ) (b : Expr) (k : ℕ) : ℕ → Expr
  | 0 => b
  | m+1 => insert i k b (copies i b k m)

theorem copies_solid (i : ℕ) (s : Solid b) (k m : ℕ) : Solid (copies i b k m) := by
  cases m with
  | zero => exact s
  | succ m => exact solid _ _ _ s

theorem control_read {k : ℕ} (g : Generated b) (s : Solid b) (len : b.columns.length = k*2+(slot i+1)) (m : ℕ) :
    Raw.fs (control i b) m = some (copies i b k m) := by
  obtain ⟨h,e,_⟩ := id s
  let d := b.columns.length
  have pos : 0 < d := by dsimp [d];omega
  have ep (i : ℕ) : raise 1 i h = raise 0 i h := by
    have z : raise 1 i b = raise 0 i b := by
      obtain ⟨x,_,rfl⟩ := (generated_iff _).mp g
      exact raise_pos i x
    apply cols_inj
    have t := congrArg Expr.columns z
    rw [e,raised_columns,raised_columns,Expr.columns_append,List.map_append,List.map_append,
      ← raised_columns h,← raised_columns h] at t
    exact (List.cons.inj t).2
  let f : Focus := ⟨1,d+1,head (slot i) .nil,0,false⟩
  let a := control i h
  have eq : Raw.fs (control i b) m = some (replace 0 0 (loop f a [] 0 m) 0 (control i b)) := by
    rw [control,Raw.fs,run,locate,Nat.zero_add]
    change splice 0 _ f _ = _
    rw [splice,if_neg (by simp only [f,Expr.columns,List.length_append,List.length_singleton];omega)]
    have r : (control i b).columns = Column.nil :: a.columns := by
      rw [e,control,← Expr.append_snoc,Expr.columns_append];rfl
    dsimp only [f]
    dsimp only [control] at r
    rw [r];simp only [Nat.sub_zero,List.drop_succ_cons,List.drop_zero,show Expr.ofColumns a.columns = a from cols_inj (TBMSY.Band.list_columns _)]
    rw [if_neg (by simp [a,control])];simp [Column.entries,retain]
  have go (j r : ℕ) : loop f a [] j (r+1) = head (slot i+j*d) .nil ::
      ((raise 0 ((j+1)*d) h).columns ++ loop f a [] (j+1) r) := by
    rw [loop,prepend,if_neg (by simp [a,control])]
    simp [f,a,control,raise,head,replace,Column.entries,Column.ofEntries,TBMSY.Band.list_columns,raised,bump,ep,slot]
  have shift (j r : ℕ) : (loop f a [] j r).map (raiseColumn 0 d) = loop f a [] (j+1) r := by
    induction r generalizing j with
    | zero => rfl
    | succ r ih =>
      rw [go,go,List.map_cons,List.map_append,ih,←raised_columns,raise_add]
      simp [head,raiseColumn,raise,bump,Nat.succ_mul,Nat.add_assoc]
  have t (r : ℕ) : (copies i b k r).columns = b.columns ++ loop f a [] 0 r := by
    induction r with
    | zero => rw [copies,loop,List.append_nil]
    | succ r ih =>
      rw [copies,insert_columns len (copies_solid i s k r),ih,go]
      have t : (b.columns ++ loop f a [] 0 r).tail = h.columns ++ loop f a [] 0 r := by
        rw [e,Expr.columns_append];rfl
      rw [t,List.map_append,←raised_columns,shift,zero_add,zero_mul,one_mul,add_zero]
  rw [eq,Option.some.injEq];apply cols_inj
  rw [control,replace,fixed0,TBMSY.Band.list_columns,t]

#print axioms control_read
end R5Pos.Zeta
