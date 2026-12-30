import R5PosIterClosure
/-! 偶数列前缀的控制式支配 ε 枚举的一切有限次迭代。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
namespace R5Pos.Iter
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep
open scoped Ordinal
open OneY.PairPTO
variable {x b y h : Expr} {c : Column} {n v : ℕ} {f : Focus}

def cap (b : Expr) := b.snoc ((head 3 .nil).snoc 1 .nil)

theorem place_columns {k : ℕ} (l : b.columns.length = k*2+4) (s : Solid x) :
    (place k b x).columns = b.columns ++ head 3 .nil ::
      x.columns.tail.map (raiseColumn 0 b.columns.length) := by
  obtain ⟨a,rfl,u⟩ := s
  have c : dress (raise 0 (k*2) (one.append a)) =
      (single (head 1 .nil)).append (sh (raise 0 (k*2) a)) := by
    apply cols_inj;rw [dressed,raised_columns,Expr.columns_append,List.map_append,List.map_append,
      ←raised_columns a,map_full u,Expr.columns_append,sh,raised_columns _ 0 2];rfl
  rw [place,image,c,Expr.columns_append,sh,raised_columns,Expr.columns_append,List.map_append,
    ←raised_columns (sh _),sh,raise_add,raise_add,raised_columns,Expr.columns_append,l];rfl

noncomputable def copies (b : Expr) (k : ℕ) : ℕ → Expr
  | 0 => b
  | m+1 => place k b (copies b k m)

theorem copies_solid (s : Solid b) (k m : ℕ) : Solid (copies b k m) := by
  cases m with
  | zero => exact s
  | succ m => exact solid _ s

theorem control_read {k : ℕ} (g : Generated b) (s : Solid b) (len : b.columns.length = k*2+4) (m : ℕ) :
    Raw.fs (cap b) m = some (copies b k m) := by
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
  let f : Focus := ⟨1,d+1,head 3 .nil,0,false⟩
  let a := cap h
  have eq : Raw.fs (cap b) m = some (replace 0 0 (loop f a [] 0 m) 0 (cap b)) := by
    rw [cap,Raw.fs,run,locate,Nat.zero_add]
    change splice 0 _ f _ = _
    rw [splice,if_neg (by simp only [f,Expr.columns,List.length_append,List.length_singleton];omega)]
    have r : (cap b).columns = Column.nil :: a.columns := by
      rw [e,cap,← Expr.append_snoc,Expr.columns_append];rfl
    dsimp only [f]
    dsimp only [cap] at r
    rw [r];simp only [Nat.sub_zero,List.drop_succ_cons,List.drop_zero,show Expr.ofColumns a.columns = a from cols_inj (TBMSY.Band.list_columns _)]
    rw [if_neg (by simp [a,cap])];simp [Column.entries,retain]
  have go (j r : ℕ) : loop f a [] j (r+1) = head (3+j*d) .nil ::
      ((raise 0 ((j+1)*d) h).columns ++ loop f a [] (j+1) r) := by
    rw [loop,prepend,if_neg (by simp [a,cap])]
    simp [f,a,cap,raise,head,replace,Column.entries,Column.ofEntries,TBMSY.Band.list_columns,raised,bump,ep]
  have shift (j r : ℕ) : (loop f a [] j r).map (raiseColumn 0 d) = loop f a [] (j+1) r := by
    induction r generalizing j with
    | zero => rfl
    | succ r ih =>
      rw [go,go,List.map_cons,List.map_append,ih,←raised_columns,raise_add]
      simp [head,raiseColumn,raise,bump,Nat.succ_mul,Nat.add_assoc]
  have t (r : ℕ) : (copies b k r).columns = b.columns ++ loop f a [] 0 r := by
    induction r with
    | zero => rw [copies,loop,List.append_nil]
    | succ r ih =>
      rw [copies,place_columns len (copies_solid s k r),ih,go]
      have t : (b.columns ++ loop f a [] 0 r).tail = h.columns ++ loop f a [] 0 r := by
        rw [e,Expr.columns_append];rfl
      rw [t,List.map_append,←raised_columns,shift,zero_add,zero_mul,one_mul,add_zero]
  rw [eq,Option.some.injEq];apply cols_inj
  rw [cap,replace,fixed0,TBMSY.Band.list_columns,t]

noncomputable def zetaAbove (a : Ordinal.{0}) := Ordinal.nfp eps (Order.succ a)

theorem zeta_bound (w : GlobalWO) {k : ℕ} (b z : BTBMS.Std) (s0 : Solid (enc b.val))
    (len : (enc b.val).columns.length = k*2+4) (pre : (source n).columns <+: (enc b.val).columns)
    (e : enc z.val = cap (enc b.val)) {a : Ordinal.{0}} (ha : a < rk w b) :
    zetaAbove a ≤ rk w z := by
  letI := w
  have g := generated_of_std z.property
  rw [e] at g
  have q := control_read (generated_of_std b.property) s0 len
  have std (m : ℕ) : ∃ y : BTBMS.Std, enc y.val = copies (enc b.val) k m := by
    obtain ⟨x,l,t⟩ := (generated_iff _).mp (hit g (q m))
    exact ⟨⟨x,l⟩,t⟩
  choose s u using std
  have iter (m : ℕ) : eps^[m] (Order.succ a) ≤ rk w (s m) := by
    induction m with
    | zero =>
      rw [show s 0 = b from Subtype.ext (enc_injective (u 0))]
      exact Order.succ_le_iff.mpr ha
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact (normal.monotone ih).trans (enumerate w len s0 pre _ _ (by rw [u,u,copies]))
  apply Ordinal.nfp_le
  intro m
  apply (iter m).trans;apply path_le
  rw [u,e];exact .single ⟨by simp [cap],m,q m⟩

#print axioms zeta_bound
end R5Pos.Iter
