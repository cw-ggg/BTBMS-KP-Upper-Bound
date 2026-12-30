import R5PosDeepStep
/-! 任意空首列标准前缀的右乘估计。成对组合副本，前缀长度无奇偶限制。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
namespace R5Pos.Deep
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope
variable {x a b y h : Expr} {c d : Column} {i r n k s t j : ℕ} {A T : Stack} {f : Focus}
open R4Validity R5AdmissibleDomain Tower
open scoped Ordinal

theorem raise_add (m d : ℕ) (x : Expr) : raise 0 d (raise 0 m x) = raise 0 (m+d) x := by
  refine Expr.rec (motive_1 := fun v => raise 0 d (raise 0 m v) = raise 0 (m+d) v)
    (motive_2 := fun c => raiseColumn 0 d (raiseColumn 0 m c) = raiseColumn 0 (m+d) c) rfl ?_ rfl ?_ x
  · intro v c u w;rw [raise,raise,raise];exact congrArg₂ Expr.snoc u w
  intro c p h u v
  simp only [raiseColumn,bump,Nat.not_lt_zero,if_false,←Nat.add_assoc]
  exact congrArg₂ (fun a z => Column.snoc a (p+m+d) z) u v

theorem raise_pos (d : ℕ) (e : BTBMS.Forest) : raise 1 d (enc e) = raise 0 d (enc e) := by
  cases e with | node cs =>
  apply cols_inj
  rw [raised_columns,raised_columns,R4Validity.columns,List.map_map,List.map_map]
  apply List.map_congr_left
  intro c hc
  apply column_eq
  simp only [Function.comp_apply,raised_entries,entries,List.map_map]
  refine List.map_congr_left fun ⟨p,h⟩ hm => ?_
  simp only [Function.comp,raised,cell,bump,Nat.not_lt_zero,if_false,Nat.succ_lt_succ_iff,raise_pos d h]
termination_by sizeOf e
decreasing_by
  have a := List.sizeOf_lt_of_mem hc
  have b := List.sizeOf_lt_of_mem hm
  simp [BTBMS.Tree.cols] at a b ⊢;omega

theorem put_assoc (a b x : Expr) : put a (put b x) = put (put a b) x := by
  apply cols_inj
  simp only [put,Expr.columns_append,List.length_append,raised_columns,List.map_append,List.append_assoc]
  rw [←raised_columns,←raised_columns,←raised_columns,raise_add,Nat.add_comm b.columns.length,raise_len,raised_columns x]
theorem rep_read_any (C : Expr) (m : ℕ) (g : Generated C) (pref : ∃ h, C = one.append h) :
    Raw.fs (mark 1 C) m = some (rep C (m+1)) := by
  obtain ⟨h,factor⟩ := pref
  let d := C.columns.length
  have pos : 0 < d := by simp [d,factor,Expr.columns_append,one,Expr.columns]
  have ep (r : ℕ) : raise 1 r C = raise 0 r C := by
    obtain ⟨e,_,rfl⟩ := (generated_iff _).mp g
    exact raise_pos r e
  have eq (r : ℕ) : (raise 0 r C).columns = Column.nil :: (raise 1 r h).columns := by
    rw [← ep,factor,raised_columns,Expr.columns_append,List.map_append,←raised_columns h];rfl
  have plus (j : ℕ) : raise 0 d (raise 1 (j*d) h) = raise 1 ((j+1)*d) h := by
    apply cols_inj
    have p := congrArg Expr.columns (raise_add (j*d) d C)
    rw [raised_columns,eq, List.map_cons,← raised_columns,← Nat.succ_mul,eq] at p
    exact (List.cons.inj p).2
  let f : Focus := ⟨1,d+1,.nil,0,false⟩
  let a := mark 1 h
  have y : Raw.fs (mark 1 C) m = some (replace 0 0 (loop f a [] 0 m) 0 (mark 1 C)) := by
    rw [mark,Raw.fs,head,run,locate,Nat.zero_add]
    change splice 0 _ f _ = _
    rw [splice,if_neg (by simp only [f,Expr.columns,List.length_append,List.length_singleton];omega)]
    have q : (C.snoc (head 1 .nil)).columns = Column.nil :: a.columns := by
      rw [factor,←Expr.append_snoc,Expr.columns_append];rfl
    dsimp only [f]
    dsimp only [head] at q
    rw [q];simp only [Nat.sub_zero,List.drop_succ_cons,List.drop_zero,show Expr.ofColumns a.columns = a from cols_inj (TBMSY.Band.list_columns _)]
    rw [if_neg (by simp [a,mark])];simp [Column.entries,retain]
  have q (j r : ℕ) : loop f a [] j (r+1) =
      Column.nil :: ((raise 1 ((j+1)*d) h).columns ++ loop f a [] (j+1) r) := by
    rw [loop,prepend,if_neg (by simp [a,mark])]
    simp [a,mark,replace,TBMSY.Band.list_columns,Column.ofEntries,Column.entries,f]
  have e (j r : ℕ) : (loop f a [] j r).map (raiseColumn 0 d) = loop f a [] (j+1) r := by
    induction r generalizing j with
    | zero => rfl
    | succ r ih => rw [q,q,List.map_cons,List.map_append,←raised_columns,plus,ih];rfl
  have z (r : ℕ) : loop f a [] 0 r = (raise 0 d (rep C r)).columns := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [q,←e 0 r,ih,rep,put,raised_columns (C.append _),Expr.columns_append,List.map_append,
        ←raised_columns C,eq,zero_add,one_mul];rfl
  rw [y,z,Option.some.injEq]
  apply cols_inj
  rw [mark,replace,fixed0,TBMSY.Band.list_columns,rep,put,Expr.columns_append]

theorem path_le (w : GlobalWO) (a b : BTBMS.Std) (q : Path (enc a.val) (enc b.val)) : rk w a ≤ rk w b := by
  letI := w
  suffices ∀ {x y}, Path x y → Generated y → ∀ i j : BTBMS.Std, enc i.val = x → enc j.val = y → rk w i ≤ rk w j from
    this q (generated_of_std b.property) a b rfl rfl
  intro x y p
  induction p with
  | refl =>
    intro _ i j u v;rw [show i=j from Subtype.ext (enc_injective (u.trans v.symm))]
  | @tail y z p s ih =>
    intro g i j u v
    obtain ⟨r,h,t⟩ := (generated_iff y).mp (generated g (.single s))
    obtain ⟨ne,n,q⟩ := s
    have e := fs_lt g ne q
    rw [← t,← v] at e
    exact (ih (hit g q) i ⟨r,h⟩ u t).trans ((Ordinal.typein_lt_typein BTBMS.Std.lt).mpr
      (show BTBMS.Std.lt ⟨r,h⟩ j from (lt_iff _ _).mp e)).le

theorem mark_bound (w : GlobalWO) (a z : BTBMS.Std) (p : ∃ h, enc a.val = one.append h)
    (g : enc z.val = mark 1 (enc a.val)) : rk w a * ω ≤ rk w z := by
  let C := enc a.val
  have ga := generated_of_std a.property
  have u (j : ℕ) : Raw.Step (rep C (j+1)) (enc z.val) := by
    rw [g];exact ⟨by simp [mark],j,rep_read_any C j ga p⟩
  have gz := generated_of_std z.property
  obtain ⟨r,h,t⟩ := (generated_iff _).mp (generated gz (.single (u 1)))
  let b : BTBMS.Std := ⟨r,h⟩
  have eq : enc b.val = put C C := by
    rw [show enc b.val = _ from t,rep,rep,rep,put.eq_def C .nil,raise,Expr.append_nil]
  have l : rk w a ≤ rk w b := by
    apply path_le
    apply R4Prefix.columns (generated_of_std b.property)
    rw [eq,put,Expr.columns_append];exact List.prefix_append ..
  have len : ∃ k, (enc b.val).columns.length = (k+1)*2 := by
    obtain ⟨d,pd⟩ := p
    have pp : 0 < C.columns.length := by simp [C,pd,Expr.columns_append,one,Expr.columns]
    refine ⟨C.columns.length - 1,?_⟩
    rw [eq,put,Expr.columns_append,List.length_append,raise_len];omega
  obtain ⟨k,len⟩ := len
  have many (j : ℕ) : ∃ v : BTBMS.Std, enc v.val = rep C (j*2+1) ∧
      rk w a * ((j+1 : ℕ) : Ordinal) ≤ rk w v := by
    induction j with
    | zero => exact ⟨a,by rw [rep,rep,put,raise,Expr.append_nil],by simp⟩
    | succ j ih =>
      obtain ⟨v,f,s⟩ := ih
      obtain ⟨y,m,o⟩ := (generated_iff _).mp (generated gz (.single (u ((j+1)*2))))
      refine ⟨⟨y,m⟩,o,?_⟩
      have q : enc y = put (enc b.val) (enc v.val) := by
        rw [o,eq,f,← put_assoc,show (j+1)*2+1=j*2+1+1+1 by omega,rep,rep.eq_2 C (j*2+1)]
      rw [show j+1+1=1+(j+1) by omega,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
      exact (add_le_add l s).trans (sum_bound w b v ⟨y,m⟩ len q)
  rw [←Ordinal.iSup_natCast,Ordinal.mul_iSup]
  apply Ordinal.iSup_le
  intro j
  obtain ⟨v,m,o⟩ := many j
  exact (mul_le_mul_right (Nat.cast_le.mpr (Nat.le_succ _)) _).trans
    (o.trans (path_le w v z (by rw [m];exact .single (u _))))
end R5Pos.Deep
