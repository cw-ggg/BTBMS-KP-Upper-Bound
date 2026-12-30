import R5PosOmega
/-! 由一个二重控制式统一界定所有有限次右乘 ω。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
namespace R5Pos.Tower
open R5Pos TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry

def handle (n : ℕ) := mark 3 (control (n+1))
theorem handle_std (n : ℕ) : Generated (handle n) := by
  let h := stair 2 (n+1)
  let a := one.snoc (head 1 h)
  have u := hit (seed_control (n+1)) (block_double h)
  have v : Generated (mark 2 a) := generated u (Archive.atom u (.inside (.columns List.nil_prefix)))
  have t := hit v (block_return h)
  have eq : raise 2 1 h = single (head 3 (raise 2 1 (stair 3 n))) := by rw [show h=stair _ _ by rfl,stair];rfl
  rw [eq] at t
  have q : Generated (a.snoc (head 1 (mark 3 .nil))) :=
    generated t (Archive.atom t (.inside (.inside (.columns List.nil_prefix))))
  have b : Raw.fs (a.snoc (head 1 (mark 3 .nil))) 1 = some (a.snoc ((head 1 .nil).snoc 1 .nil)) := rfl
  have c := hit q b
  have k : Raw.fs (a.snoc ((head 1 .nil).snoc 1 .nil)) 1 =
      some ((mark 1 a).snoc (head 3 (raise 1 2 h))) := by
    simp [Raw.fs,a,head,mark,run,one,locate,splice,Expr.columns,retain,Column.entries,loop,prepend,
      replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries,raised]
  have g := hit c k
  exact generated g (Archive.atom g (.inside (.columns List.nil_prefix)))

noncomputable def tower (n : ℕ) : ℕ → Expr
  | 0 => limitChild (n+2)
  | k+1 => mark 1 (tower n k)

theorem handle_read (n m : ℕ) : Raw.fs (handle n) m = some (tower n (m+1)) := by
  let f : Focus := ⟨3,4,.nil,0,false⟩
  let a := single (head 3 .nil)
  have q (j k : ℕ) : loop f a [(1,.nil)] j k = List.replicate k (head 1 .nil) := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      rw [loop,prepend,if_neg (by simp [a,single])]
      simp [f,a,head,single,raise,replace,TBMSY.Band.list_columns,
        Expr.columns,Column.entries,Column.ofEntries,List.replicate_succ] at ih ⊢
      exact ih _
  have y : Raw.fs (handle n) m = some (replace 0 0 (loop f a [(1,.nil)] 0 m) 0 (handle n)) := by
    simp [handle,control,Raw.fs,mark,one,head,run,locate,splice,Expr.columns,retain,Column.entries,Expr.ofColumns]
    rfl
  have u : (tower n (m+1)).columns = (control (n+1)).columns ++ List.replicate m (head 1 .nil) := by
    clear y
    induction m with
    | zero => simp [tower,limitChild,stair,control,one,head,mark,Expr.columns]
    | succ m ih => rw [tower,mark,Expr.columns,ih,List.append_assoc,List.replicate_succ']
  rw [y,q,Option.some.injEq]
  apply Scope.cols_inj
  rw [handle,mark,replace,fixed0,TBMSY.Band.list_columns,u]

variable {x y b : Expr} {k n : ℕ}

theorem shift_twice (d : ℕ) (x : Expr) : sh (raise 0 d x) = raise 0 (d+2) x := by
  refine Expr.rec (motive_1 := fun v => sh (raise 0 d v) = raise 0 (d+2) v)
    (motive_2 := fun c => sc (raiseColumn 0 d c) = raiseColumn 0 (d+2) c) rfl ?_ rfl ?_ x
  · intro v c u w;rw [sh,raise,raise,raise];exact congrArg₂ Expr.snoc u w
  intro c p h u v
  simp only [sc,raiseColumn,bump,Nat.not_lt_zero,if_false,←Nat.add_assoc]
  exact congrArg₂ (fun a z => Column.snoc a (p+d+2) z) u v

def put (a x : Expr) := a.append (raise 0 a.columns.length x)


theorem put_lt (l : b.columns.length = k*2) : ExprLt (put b x) (put b y) ↔ ExprLt x y := by
  have p (t : List Column) (a u : Expr) :
      lexRun ((t ++ a.columns).map columnCmp) (t ++ u.columns) = TBMS.Native.cmp a u := by
    induction t with
    | nil => rw [List.nil_append,List.nil_append,TBMS.Native.cmp,expr_comparators]
    | cons c t ih => simp only [List.cons_append,List.map_cons,lexRun,(columnCmp_eq_iff c c).mpr rfl,ih]
  have e : TBMS.Native.cmp (raise 0 (k*2) x) (raise 0 (k*2) y) = TBMS.Native.cmp x y := by
    clear l
    induction k with
    | zero => rw [Nat.zero_mul,fixed0,fixed0]
    | succ k ih => rw [Nat.succ_mul,←shift_twice,←shift_twice,compare_sh];exact ih
  unfold ExprLt
  rw [put,put,l,TBMS.Native.cmp,expr_comparators,Expr.columns_append,Expr.columns_append,p,e]

theorem put_step (a : Raw.Step x y) (l : b.columns.length = (k+1)*2) : Raw.Step (put b x) (put b y) := by
  obtain ⟨ne,n,t⟩ := a
  have h (j : ℕ) : raise 0 (j*2) y ≠ .nil ∧ run (j*2) (raise 0 (j*2) y) n = some (raise 0 (j*2) x) := by
    induction j with
    | zero => rw [Nat.zero_mul,fixed0,fixed0];exact ⟨ne,t⟩
    | succ j ih =>
      rw [Nat.succ_mul,←shift_twice,←shift_twice]
      have f := run_sh _ ih.1 .nil _ _ (j*2+2) _ rfl ih.2
      rw [nil_app,nil_app] at f
      exact ⟨fun a => ih.1 ((sh_nil _).mp a),f⟩
  rw [put,put,l,Nat.succ_mul,←shift_twice,←shift_twice]
  refine ⟨?_,n,run_sh _ (h k).1 _ _ _ 0 _ (by omega) (h k).2⟩
  intro g
  have := congrArg (fun a : Expr => a.columns.length) g
  simp only [Expr.columns_append,List.length_append,Expr.columns,List.length_nil] at this;omega

open R4Validity R5AdmissibleDomain

theorem sum_bound (w : GlobalWO) (a x z : BTBMS.Std) (l : (enc a.val).columns.length = (k+1)*2)
    (g : enc z.val = put (enc a.val) (enc x.val)) : rk w a + rk w x ≤ rk w z := by
  letI := w
  induction x using w.wf.induction generalizing z with
  | h x ih =>
    by_cases hx : rk w x = 0
    · rw [hx,add_zero]
      apply le_of_not_gt
      intro u
      have t := (lt_iff _ _).mpr (show z.val < a.val from (Ordinal.typein_lt_typein BTBMS.Std.lt).mp u)
      rw [g] at t
      have v : ExprLt (put (enc a.val) (enc x.val)) (put (enc a.val) .nil) := by simp only [put,raise,Expr.append_nil] at t ⊢;exact t
      rw [put_lt l] at v
      cases e : enc x.val <;> rw [e] at v <;> simp [ExprLt,TBMS.Native.cmp,expr_comparators,Expr.columns] at v
      · cases v
      rename_i d c; cases e : d.columns <;> rw [e] at v <;> cases v
    apply (Ordinal.add_le_iff hx).mpr
    intro r hr
    obtain ⟨y,rfl⟩ := Ordinal.typein_surj BTBMS.Std.lt (hr.trans (Ordinal.typein_lt_type _ x))
    have e : y.val < x.val := (Ordinal.typein_lt_typein BTBMS.Std.lt).mp hr
    have u : Path (put (enc a.val) (enc y.val)) (enc z.val) := by
      rw [g];exact Relation.ReflTransGen.lift (put (enc a.val)) (fun _ _ t => put_step t l) _ _ (between w x y e)
    obtain ⟨v,h,t⟩ := path_of_std z.property u
    apply lt_of_le_of_lt (ih y e ⟨v,h⟩ t)
    apply (Ordinal.typein_lt_typein BTBMS.Std.lt).mpr
    apply (lt_iff _ _).mp
    change ExprLt (enc v) _
    rw [t,g,put_lt l];exact (lt_iff _ _).mpr e

theorem length (n k : ℕ) : (tower n k).columns.length=k+2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [tower,mark,Expr.columns,ih]

noncomputable def body (n : ℕ) : ℕ → Expr
  | 0 => stair 1 (n+2)
  | k+1 => mark 1 (body n k)

theorem factor (n k : ℕ) : tower n k = one.append (body n k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tower,body,mark,mark,Expr.append_snoc,ih]

theorem plus_body (n k d j : ℕ) :
    raise 0 d (raise 1 (j*d) (body n k)) = raise 1 ((j+1)*d) (body n k) := by
  have e (i m : ℕ) (hi : 0 < i) :
      raise 0 d (raise 1 (j*d) (stair i m)) = raise 1 ((j+1)*d) (stair i m) := by
    induction m generalizing i with
    | zero => rfl
    | succ m ih =>
      simp only [stair,raise,raiseColumn,bump,show ¬ i < 1 by omega,Nat.not_lt_zero,if_false,ih (i+1) (by omega),
        Nat.succ_mul,←Nat.add_assoc]
  induction k with
  | zero => exact e _ _ (by decide : 0 < 1)
  | succ k ih => simp only [body,mark,head,raise,raiseColumn,bump,Nat.not_lt_zero,lt_self_iff_false,if_false,ih,
      Nat.succ_mul,←Nat.add_assoc]

noncomputable def rep (a : Expr) : ℕ → Expr
  | 0 => .nil
  | m+1 => put a (rep a m)

theorem rep_read (n k m : ℕ) : Raw.fs (tower n (k+1)) m = some (rep (tower n k) (m+1)) := by
  let C := tower n k
  let f : Focus := ⟨1,k+3,.nil,0,false⟩
  let a := mark 1 (body n k)
  have y : Raw.fs (tower n (k+1)) m = some (replace 0 0 (loop f a [] 0 m) 0 (tower n (k+1))) := by
    rw [tower,mark,Raw.fs,head,run,locate,length,Nat.zero_add]
    change splice 0 _ f _ = _
    rw [splice,if_neg (by simp [f,Expr.columns,length])]
    have h : (C.snoc (head 1 .nil)).columns = Column.nil :: a.columns := by
      rw [show C=tower n k by rfl,factor,←Expr.append_snoc,Expr.columns_append];rfl
    dsimp only [f]
    dsimp only [C,head] at h
    rw [h]; simp only [Nat.sub_zero,List.drop_succ_cons,List.drop_zero,show Expr.ofColumns a.columns = a from Scope.cols_inj (TBMSY.Band.list_columns _)]
    rw [if_neg (by simp [a,mark])];simp [Column.entries,retain]
  let d := k+2
  have q (j r : ℕ) : loop f a [] j (r+1) =
      Column.nil :: ((raise 1 ((j+1)*d) (body n k)).columns ++ loop f a [] (j+1) r) := by
    rw [loop,prepend,if_neg (by simp [a,mark])]
    simp [a,mark,replace,TBMSY.Band.list_columns,Column.ofEntries,Column.entries,f,d]
  have e (j r : ℕ) : (loop f a [] j r).map (raiseColumn 0 d) = loop f a [] (j+1) r := by
    induction r generalizing j with
    | zero => rfl
    | succ r ih => rw [q,q,List.map_cons,List.map_append,←raised_columns,plus_body,ih];rfl
  have z (r : ℕ) : loop f a [] 0 r = (raise 0 d (rep C r)).columns := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [q,←e 0 r,ih,rep,put,raised_columns (C.append _),Expr.columns_append,show C.columns.length=d from length n k]
      have g : (raise 0 d C).columns = Column.nil :: (raise 1 ((0+1)*d) (body n k)).columns := by
        have b := plus_body n k d 0
        rw [Nat.zero_mul,fixed0] at b
        rw [show C=tower n k by rfl,factor,raised_columns,Expr.columns_append,List.map_append,←raised_columns (body n k),b];rfl
      rw [List.map_append,←raised_columns C,g];rfl
  rw [y,z,Option.some.injEq]
  apply Scope.cols_inj
  rw [tower,mark,replace,fixed0,TBMSY.Band.list_columns,rep,put,Expr.columns_append,length]

open scoped Ordinal

theorem even_bound (w : GlobalWO) (n k : ℕ) (a z : BTBMS.Std)
    (g : enc a.val = tower n (k*2)) (q : enc z.val = tower n (k*2+1)) :
    rk w a * ω ≤ rk w z := by
  letI := w
  have len : (enc a.val).columns.length = (k+1)*2 := by rw [g,length];omega
  have many (j : ℕ) : ∃ b : BTBMS.Std, enc b.val = rep (enc a.val) (j+1) ∧
      rk w a * ((j+1 : ℕ) : Ordinal) ≤ rk w b := by
    induction j with
    | zero => exact ⟨a,by rw [rep,rep,put,raise,Expr.append_nil],by simp⟩
    | succ j ih =>
      obtain ⟨b,t,l⟩ := ih
      have y := rep_read n (k*2) (j+1)
      rw [←g,←q] at y
      obtain ⟨c,h,e⟩ := (generated_iff _).mp (hit (generated_of_std z.property) y)
      refine ⟨⟨c,h⟩,e,?_⟩
      rw [rep,←t] at e
      rw [show j+1+1=1+(j+1) by omega,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
      exact (add_le_add_right l _).trans (sum_bound w a b ⟨c,h⟩ len e)
  rw [←Ordinal.iSup_natCast,Ordinal.mul_iSup]
  apply Ordinal.iSup_le
  intro j
  obtain ⟨b,h,t⟩ := many j
  have u := rep_read n (k*2) j
  rw [←g,←q,←h] at u
  have d := fs_lt (generated_of_std z.property) (by rw [q,tower,mark];simp) u
  have e : rk w b < rk w z := (Ordinal.typein_lt_typein BTBMS.Std.lt).mpr ((lt_iff _ _).mp d)
  exact (mul_le_mul_right (Nat.cast_le.mpr (Nat.le_succ _)) _).trans (t.trans e.le)

theorem tick (n k : ℕ) : Raw.fs (tower n (k+1)) 0 = some (tower n k) := by
  rw [rep_read,rep,rep,put,raise,Expr.append_nil]

theorem steps (w : GlobalWO) (n k : ℕ) : ∃ a : BTBMS.Std, enc a.val = tower n (k*2) ∧
    rk w (point (n+1)) * ω ^ k ≤ rk w a := by
  letI := w
  induction k with
  | zero => exact ⟨point (n+1),enc_seed (n+2),by simp⟩
  | succ k ih =>
    obtain ⟨a,g,b⟩ := ih
    have u := hit (handle_std n) (handle_read n (k*2+1))
    obtain ⟨z,h,t⟩ := (generated_iff _).mp u
    obtain ⟨y,l,e⟩ := (generated_iff _).mp (hit u (tick n (k*2+1)))
    refine ⟨⟨z,h⟩,by rw [Nat.succ_mul];exact t,?_⟩
    have j := even_bound w n k a ⟨y,l⟩ g e
    have d := fs_lt u (by rw [tower,mark];simp) (tick n (k*2+1))
    rw [←e,←t] at d
    have v : rk w ⟨y,l⟩ < rk w ⟨z,h⟩ := (Ordinal.typein_lt_typein BTBMS.Std.lt).mpr ((lt_iff _ _).mp d)
    rw [pow_succ,←mul_assoc];exact ((mul_le_mul_left b _).trans j).trans v.le

theorem handle_bound (w : GlobalWO) (n : ℕ) :
    ∃ z : BTBMS.Std, enc z.val = handle n ∧ rk w (point (n+1)) * ω ^ ω ≤ rk w z := by
  letI := w
  obtain ⟨z,h,t⟩ := (generated_iff _).mp (handle_std n)
  refine ⟨⟨z,h⟩,t,?_⟩
  have e : (ω:Ordinal.{0}) ^ ω = ⨆ k : ℕ, (ω:Ordinal.{0}) ^ k := by
    conv => lhs;rhs;rw [←Ordinal.iSup_natCast]
    rw [(Ordinal.isNormal_opow Ordinal.one_lt_omega0).map_iSup Ordinal.bddAbove_of_small]
    exact iSup_congr fun k => Ordinal.opow_natCast _ _
  rw [e,Ordinal.mul_iSup]
  apply Ordinal.iSup_le
  intro k
  obtain ⟨a,g,l⟩ := steps w n k
  have q := handle_read n (k*2)
  have v := hit (handle_std n) q
  obtain ⟨y,u,f⟩ := (generated_iff _).mp v
  have d := fs_lt v (by rw [tower,mark];simp) (tick n (k*2))
  have r := fs_lt (handle_std n) (by simp [handle,mark]) q
  rw [←g,←f] at d
  rw [←f,←t] at r
  have s : a.val < z := ((lt_iff _ _).mp d).trans ((lt_iff _ _).mp r)
  exact l.trans ((Ordinal.typein_lt_typein BTBMS.Std.lt).mpr (show BTBMS.Std.lt a ⟨z,h⟩ from s)).le

theorem times_omega_pow_omega (w : GlobalWO) {a : Ordinal.{0}} (ha : a < B w) : a * ω ^ ω < B w := by
  letI := w
  obtain ⟨x,rfl⟩ := Ordinal.typein_surj BTBMS.Std.lt ha
  obtain ⟨n,b⟩ := cover x.property
  have h : x.val < (point (n+1)).val := lt_of_le_of_lt b (seed_strict (show n < n+2 by omega))
  have l : rk w x < rk w (point (n+1)) := (Ordinal.typein_lt_typein BTBMS.Std.lt).mpr h
  obtain ⟨z,_,e⟩ := handle_bound w n
  exact ((mul_le_mul_left l.le _).trans e).trans_lt (Ordinal.typein_lt_type _ z)

#print axioms times_omega_pow_omega
end R5Pos.Tower
