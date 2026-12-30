import R5PosDeepEpsilon
import IBLPShift.Epsilon
/-! 任意正偶长且仅首列为空的普通式的双头扩展。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
namespace R5Pos.Deep
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope
variable {x a b y h : Expr} {c d : Column} {i r n k s t j : ℕ} {A T : Stack} {f : Focus}
open R4Validity R5AdmissibleDomain Tower
open scoped Ordinal
open OneY.PairPTO

def Solid (C : Expr) : Prop := ∃ h, C = one.append h ∧ Full h

noncomputable def trail (h : Expr) (d : ℕ) : ℕ → ℕ → List Column
  | _,0 => []
  | j,m+1 => head (1+j*d) .nil :: ((raise 0 ((j+1)*d) h).columns ++ trail h d (j+1) m)

theorem trail_live (v : Full h) (d j m : ℕ) : ∀ c ∈ trail h d j m, c ≠ .nil := by
  induction m generalizing j with
  | zero => simp [trail]
  | succ m ih =>
    intro c q
    rw [trail] at q
    rcases List.mem_cons.mp q with rfl|q
    · simp [head]
    rcases List.mem_append.mp q with q|q
    · rw [raised_columns] at q
      obtain ⟨b,u,rfl⟩ := List.mem_map.mp q
      have t := v _ u
      cases b <;> simp_all [raiseColumn]
    exact ih _ _ q

theorem trail_move (h : Expr) (d j m : ℕ) :
    (trail h d j m).map (raiseColumn 0 d) = trail h d (j+1) m := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    rw [trail,trail,List.map_cons,List.map_append,←raised_columns,raise_add,ih]
    simp [head,raiseColumn,bump,raise,Nat.succ_mul,Nat.add_assoc]

theorem weave_cols (len : b.columns.length = (k+1)*2) (eq : x.columns = .nil :: h.columns) (u : Full h) :
    (weave b k x).columns = b.columns ++ head 1 .nil :: (raise 0 b.columns.length h).columns := by
  rw [weave,extend,Expr.columns_append,dressed,raised_columns,eq,List.map_cons,List.map_cons,
    ←raised_columns,len,Nat.succ_mul,← Tower.shift_twice,sh,raised_columns (raise 0 (k*2) h)]
  rw [map_full u];rfl

noncomputable def seq (b : Expr) (k : ℕ) : ℕ → Expr
  | 0 => b
  | m+1 => weave b k (seq b k m)

theorem seq_cols (len : b.columns.length = (k+1)*2) (eq : b = one.append h) (u : Full h) (m : ℕ) :
    (seq b k m).columns = b.columns ++ trail h b.columns.length 0 m := by
  let d := b.columns.length
  induction m with
  | zero => rw [seq,trail,List.append_nil]
  | succ m ih =>
    let H := Expr.ofColumns (h.columns ++ trail h d 0 m)
    have he : (seq b k m).columns = .nil :: H.columns := by
      rw [ih,show b.columns = .nil :: h.columns by rw [eq,Expr.columns_append];rfl]
      rw [show H = Expr.ofColumns _ from rfl,TBMSY.Band.list_columns,List.cons_append]
      rw [show d = b.columns.length from rfl,show b.columns = .nil :: h.columns by rw [eq,Expr.columns_append];rfl]
    have hv : Full H := by
      intro c e;rw [show H = Expr.ofColumns _ from rfl,TBMSY.Band.list_columns] at e
      exact (List.mem_append.mp e).elim (u c) (trail_live u d 0 m c)
    rw [seq,weave_cols len he hv,trail,zero_mul,add_zero,zero_add,one_mul,raised_columns H,
      show H = Expr.ofColumns _ from rfl,TBMSY.Band.list_columns,List.map_append,←raised_columns,trail_move]

theorem pair_read_any (len : b.columns.length = (k+1)*2) (g : Generated b) (p : Solid b) (m : ℕ) :
    Raw.fs (pair b) m = some (seq b k m) := by
  obtain ⟨h,eq,u⟩ := p
  let d := b.columns.length
  let f : Focus := ⟨1,d+1,head 1 .nil,0,false⟩
  let a := pair h
  have pos : 0 < d := by dsimp [d];omega
  have ep (i : ℕ) : raise 1 i h = raise 0 i h := by
    have z : raise 1 i b = raise 0 i b := by
      obtain ⟨e,_,rfl⟩ := (generated_iff _).mp g
      exact raise_pos i e
    apply cols_inj
    have t := congrArg Expr.columns z
    rw [eq,raised_columns,raised_columns,Expr.columns_append,List.map_append,List.map_append,
      ← raised_columns h,← raised_columns h] at t
    exact (List.cons.inj t).2
  have q (j n : ℕ) : loop f a [] j n = trail h d j n := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      rw [loop,ih,trail,prepend,if_neg (by simp [a,pair])]
      simp [f,a,pair,replace,head,raise,bump,TBMSY.Band.list_columns,
        Column.entries,Column.ofEntries,raised,ep]
  have y : Raw.fs (pair b) m = some (replace 0 0 (loop f a [] 0 m) 0 (pair b)) := by
    rw [pair,Raw.fs,run,locate,Nat.zero_add]
    change splice 0 _ f _ = _
    rw [splice,if_neg (by simp only [f,Expr.columns,List.length_append,List.length_singleton];omega)]
    have r : (pair b).columns = Column.nil :: a.columns := by
      rw [eq,pair,← Expr.append_snoc,Expr.columns_append];rfl
    dsimp only [f]
    dsimp only [pair] at r
    rw [r];simp only [Nat.sub_zero,List.drop_succ_cons,List.drop_zero,show Expr.ofColumns a.columns = a from cols_inj (TBMSY.Band.list_columns _)]
    rw [if_neg (by simp [a,pair])];simp [Column.entries,retain]
  rw [y,q,Option.some.injEq]
  apply cols_inj
  rw [pair,replace,fixed0,TBMSY.Band.list_columns,seq_cols len eq u]

#print axioms pair_read_any
end R5Pos.Deep
