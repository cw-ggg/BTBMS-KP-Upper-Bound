import R5PosIterZeta
/-! 一个控制式同时界定有限次取下一个 ζ 数。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
namespace R5Pos.Iter
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep
open scoped Ordinal
open OneY.PairPTO
variable {x b y h : Expr} {c : Column} {n v : ℕ} {f : Focus}

def roof (x : Expr) := mark (x.columns.length+1) (cap x)

noncomputable def row (x : Expr) : ℕ → Expr
  | 0 => x
  | m+1 => cap (row x m)

theorem read_guard (x : Expr) (m : ℕ) : Raw.fs (roof x) m = some (row x (m+1)) := by
  let i := x.columns.length+1
  let f : Focus := ⟨i,i+1,.nil,0,false⟩
  let a := single (head i .nil)
  let r := (head 3 .nil).snoc 1 .nil
  have q (j k : ℕ) : loop f a [(3,.nil),(1,.nil)] j k = List.replicate k r := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      rw [loop,prepend,if_neg (by simp [a,single])]
      simp [f,a,r,head,single,raise,replace,TBMSY.Band.list_columns,
        Expr.columns,Column.entries,Column.ofEntries,List.replicate_succ] at ih ⊢
      exact ih _
  have y : Raw.fs (roof x) m = some (replace 0 0 (loop f a [(3,.nil),(1,.nil)] 0 m) 0 (roof x)) := by
    rw [roof,mark,Raw.fs,head,run,locate,Nat.zero_add,show (cap x).columns.length = i by simp [i,cap,Expr.columns]]
    change splice 0 _ f _ = _
    rw [splice,if_neg (by simp only [f,i,cap,Expr.columns,List.length_append,List.length_singleton];omega)]
    have y : ((cap x).snoc (head i .nil)).columns = x.columns ++ [r,head i .nil] := by rw [Expr.columns,cap,Expr.columns,List.append_assoc];rfl
    dsimp only [f,head] at y ⊢
    rw [y,Nat.sub_zero,show i-1=x.columns.length from rfl,List.getElem?_append_right le_rfl,List.drop_append,
      List.drop_eq_nil_of_le (by omega),show i-x.columns.length=1 by omega]
    simp [a,r,head,Column.entries,retain,Expr.ofColumns,single,i]
  have u : (row x (m+1)).columns = (cap x).columns ++ List.replicate m r := by
    clear y
    induction m with
    | zero => rw [List.replicate_zero,List.append_nil];rfl
    | succ m ih => rw [row,cap,Expr.columns,ih,List.append_assoc,List.replicate_succ']
  rw [y,q,Option.some.injEq]
  apply cols_inj
  rw [roof,mark,replace,fixed0,TBMSY.Band.list_columns,u]

theorem row_props (p : Solid b) (m : ℕ) : Solid (row b m) ∧ (row b m).columns.length = m+b.columns.length ∧
    b.columns <+: (row b m).columns := by
  induction m with
  | zero => exact ⟨p,by rw [row,zero_add],List.prefix_refl _⟩
  | succ m ih =>
    rw [row,cap,Expr.columns,List.length_append,List.length_singleton,ih.2.1]
    refine ⟨?_,by omega,ih.2.2.trans (List.prefix_append ..)⟩
    obtain ⟨h,e,p⟩ := ih.1
    refine ⟨cap h,by rw [e,cap,Expr.append_snoc],?_⟩
    intro c l;rcases List.mem_append.mp l with l|l
    · exact p c l
    obtain rfl := List.mem_singleton.mp l;simp

noncomputable def zetaLimit (a : Ordinal.{0}) := ⨆ m : ℕ, zetaAbove^[m] a

theorem limit_bound (w : GlobalWO) {k : ℕ} (b z : BTBMS.Std) (s0 : Solid (enc b.val))
    (len : (enc b.val).columns.length = k*2+4) (pre : (source n).columns <+: (enc b.val).columns)
    (t : enc z.val = roof (enc b.val)) {a : Ordinal.{0}} (ha : a < rk w b) :
    zetaLimit a ≤ rk w z := by
  letI := w
  have g := generated_of_std z.property
  rw [t] at g
  have std (m : ℕ) : ∃ y : BTBMS.Std, enc y.val = row (enc b.val) m := by
    cases m with
    | zero => exact ⟨b,rfl⟩
    | succ m =>
      obtain ⟨y,u,e⟩ := (generated_iff _).mp (hit g (read_guard (enc b.val) m))
      exact ⟨⟨y,u⟩,e⟩
  choose s u using std
  have lt (m : ℕ) : rk w (s m) < rk w (s (m+1)) := by
    have l : rk w (s m) ≤ rk w (s (m+1)) := by
      apply path_le;apply R4Prefix.columns (generated_of_std (s _).property)
      rw [u,u,row,cap,Expr.columns];exact List.prefix_append ..
    refine l.lt_of_ne fun e => ?_
    have eq : s m = s (m+1) := (Ordinal.typein BTBMS.Std.lt).injective e
    have q := congrArg (fun a : BTBMS.Std => (enc a.val).columns.length) eq
    rw [u,u,(row_props s0 _).2.1,(row_props s0 _).2.1] at q;omega
  have bound (m : ℕ) : zetaAbove^[m] a < rk w (s (m*2)) := by
    induction m with
    | zero => rw [Nat.zero_mul,show s 0 = b from Subtype.ext (enc_injective (u 0))];exact ha
    | succ m ih =>
      obtain ⟨p,l,v⟩ := row_props s0 (m*2)
      rw [←u] at p l v
      rw [Function.iterate_succ_apply',Nat.succ_mul]
      exact (zeta_bound (k:=m+k) w _ (s (m*2+1)) p (by omega) (pre.trans v) (by rw [u,u,row]) ih).trans_lt (lt _)
  apply Ordinal.iSup_le
  intro m
  apply ((bound m).trans (lt _)).le.trans
  apply path_le;rw [t,u]
  exact .single ⟨by simp [roof,mark],m*2,read_guard (enc b.val) _⟩

theorem zeta_limit (w : GlobalWO) {a : Ordinal.{0}} (ha : a < B w) : zetaLimit a < B w := by
  letI := w
  obtain ⟨n,h⟩ := large w ha
  have l : rk w (point (n+1)) < rk w (point (n+2)) :=
    (Ordinal.typein_lt_typein BTBMS.Std.lt).mpr (seed_strict (by omega : n+2<n+3))
  obtain ⟨z,g,t⟩ := (generated_iff _).mp (guard_gen n)
  obtain ⟨b,r,e⟩ := (generated_iff (source n)).mp (generated (control_gen n)
    (R4Prefix.columns (control_gen n) (List.prefix_append ..)))
  let y : BTBMS.Std := ⟨b,r⟩
  have v : enc y.val = source n := e
  have lo : rk w (point (n+2)) ≤ rk w y := by
    apply path_le;apply R4Prefix.columns (generated_of_std y.property)
    rw [v,source,base,pair,show enc (point (n+2)).val = limitChild (n+3) from enc_seed (n+3)]
    exact (List.prefix_append ..).trans (List.prefix_append ..)
  have u := limit_bound (n:=n) (k:=0) w y ⟨z,g⟩ (by rw [v];exact source_solid _) (by rw [v];rfl)
    (by rw [v]) (by rw [v];exact t) ((h.trans l).trans_le lo)
  exact u.trans_lt (Ordinal.typein_lt_type BTBMS.Std.lt ⟨z,g⟩)

theorem zeta (w : GlobalWO) {a : Ordinal.{0}} (ha : a < B w) : zetaAbove a < B w :=
  (Ordinal.le_iSup (fun j : ℕ => zetaAbove^[j] a) 1).trans_lt (zeta_limit w ha)

#print axioms zeta_limit
end R5Pos.Iter
