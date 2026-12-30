import R5PosIterLimit
/-! 两列一组的重复，得到 ζ 后继的第二层极限。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
namespace R5Pos.Iter
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep
open scoped Ordinal
open OneY.PairPTO
variable {x b y h : Expr} {c : Column} {n v : ℕ} {f : Focus}

def double (n : ℕ) := mark 5 (guard n)

theorem double_gen (n : ℕ) : Generated (double n) := by
  let a := controller n
  let c := head 5 .nil
  have e : Raw.fs (a.snoc (head 5 (stair 6 1))) 1 = some (a.snoc (c.snoc 5 .nil)) := rfl
  have t : Raw.fs (a.snoc (c.snoc 5 .nil)) 1 = some (a.snoc (c.snoc 1 .nil)) := by
    simp [Raw.fs,a,c,controller,source,base,head,pair,run,one,locate,splice,Expr.columns,retain,Column.entries,
      loop,prepend,replace,fixed0,raise,Expr.ofColumns,bump,Column.ofEntries,raised,TBMS.Native.cmp,expr_comparators,lexRun]
  let h := stair 2 (n+2)
  have q : Raw.fs (a.snoc (c.snoc 1 .nil)) 1 = some (((((a.snoc c).snoc (head 6 (raise 1 5 h))).snoc
      ((head 6 .nil).snoc 6 .nil)).snoc (head 8 (raise 1 5 (stair 4 1)))).snoc ((head 8 .nil).snoc 6 .nil)) := by
    simp [Raw.fs,h,a,c,controller,source,base,head,pair,run,one,locate,splice,Expr.columns,retain,Column.entries,
      loop,prepend,replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries,raised]
  have g := hit (hit (hit (raised_guard n) e) t) q
  have b : Generated ((a.snoc c).snoc (head 6 (raise 1 5 h))) := generated g (R4Prefix.columns g
    (((List.prefix_append ..).trans (List.prefix_append ..)).trans (List.prefix_append ..)))
  have u : Generated (mark 6 (a.snoc c)) := generated b (Archive.atom b (.inside (.columns List.nil_prefix)))
  have r : Raw.fs (mark 6 (a.snoc c)) 1 = some (double n) := by
    simp [Raw.fs,a,c,controller,source,base,head,pair,mark,guard,double,run,one,locate,splice,Expr.columns,retain,
      Column.entries,loop,prepend,replace,fixedCol,raise,Expr.ofColumns,Column.ofEntries]
  exact hit u r

noncomputable def blocks (n : ℕ) : ℕ → Expr
  | 0 => source n
  | m+1 => roof (blocks n m)

theorem props (n m : ℕ) : Solid (blocks n m) ∧ (blocks n m).columns.length = m*2+4 ∧
    (source n).columns <+: (blocks n m).columns := by
  induction m with
  | zero => exact ⟨source_solid n,rfl,List.prefix_refl _⟩
  | succ m ih =>
    rw [blocks,roof,mark,cap,Expr.columns,Expr.columns,List.length_append,List.length_append,List.length_singleton,List.length_singleton,ih.2.1]
    refine ⟨?_,by omega,(ih.2.2.trans (List.prefix_append ..)).trans (List.prefix_append ..)⟩
    obtain ⟨h,e,p⟩ := ih.1
    refine ⟨mark (m*2+4+1) (cap h),by rw [e,mark,cap,Expr.append_snoc,Expr.append_snoc],?_⟩
    intro c l
    rcases List.mem_append.mp l with l|l
    · rcases List.mem_append.mp l with l|l
      · exact p c l
      obtain rfl := List.mem_singleton.mp l;simp
    obtain rfl := List.mem_singleton.mp l;simp [head]

theorem read_double (n m : ℕ) : Raw.fs (double n) m = some (blocks n (m+1)) := by
  let f : Focus := ⟨5,7,.nil,0,false⟩
  let a := mark 5 (mark 5 .nil)
  let r := (head 3 .nil).snoc 1 .nil
  let L := loop f a [(3,.nil),(1,.nil)]
  have q (j k : ℕ) : L j (k+1) = r :: head (5+(j+1)*2) .nil :: L (j+1) k := by
    unfold L;rw [loop,prepend,if_neg (by simp [a,mark])]
    simp [f,a,r,head,mark,raise,replace,TBMSY.Band.list_columns,Expr.columns,Column.entries,
      Column.ofEntries,raiseColumn,bump]
  have t (j k : ℕ) : L j (k+1) = L j k ++ [r,head (5+(j+k+1)*2) .nil] := by
    induction k generalizing j with
    | zero => rw [q];rfl
    | succ k ih => rw [q,q j k,ih,List.cons_append,List.cons_append,show j+1+k = j+(k+1) by omega]
  have y : Raw.fs (double n) m = some (replace 0 0 (L 0 m) 0 (double n)) := by
    simp [double,guard,controller,source,base,pair,Raw.fs,mark,one,head,run,locate,splice,Expr.columns,retain,
      Column.entries,Expr.ofColumns]
    rfl
  have u : (blocks n (m+1)).columns = (guard n).columns ++ L 0 m := by
    clear y
    induction m with
    | zero => rw [show L 0 0 = [] from rfl,List.append_nil];rfl
    | succ m ih =>
      rw [blocks,roof,mark,cap,Expr.columns,Expr.columns,(props _ _).2.1,ih,t]
      rw [List.append_assoc,List.append_assoc,Nat.zero_add,show (m+1)*2+4+1=5+(m+1)*2 by omega];rfl
  rw [y,Option.some.injEq]
  apply cols_inj
  rw [double,mark,replace,fixed0,TBMSY.Band.list_columns,u]

noncomputable def twiceLimit (a : Ordinal.{0}) := ⨆ i : ℕ, zetaLimit^[i] a

theorem strict (w : GlobalWO) {a : Ordinal.{0}} (ha : a < B w) : twiceLimit a < B w := by
  letI := w
  obtain ⟨n,h⟩ := large w ha
  have l : rk w (point (n+1)) < rk w (point (n+2)) :=
    (Ordinal.typein_lt_typein BTBMS.Std.lt).mpr (seed_strict (by omega : n+2<n+3))
  have g := double_gen n
  obtain ⟨z,v,e⟩ := (generated_iff _).mp g
  have std (m : ℕ) : ∃ y : BTBMS.Std, enc y.val = blocks n m := by
    cases m with
    | zero =>
      have b := control_gen n
      obtain ⟨x,u,t⟩ := (generated_iff (source n)).mp (generated b (R4Prefix.columns b (List.prefix_append ..)))
      exact ⟨⟨x,u⟩,t⟩
    | succ m =>
      obtain ⟨y,u,t⟩ := (generated_iff _).mp (hit g (read_double n m))
      exact ⟨⟨y,u⟩,t⟩
  choose s u using std
  have lt (m : ℕ) : rk w (s m) < rk w (s (m+1)) := by
    have t : rk w (s m) ≤ rk w (s (m+1)) := by
      apply path_le;apply R4Prefix.columns (generated_of_std (s _).property)
      rw [u,u,blocks,roof,mark,cap,Expr.columns,Expr.columns]
      exact (List.prefix_append ..).trans (List.prefix_append ..)
    refine t.lt_of_ne fun a => ?_
    have eq : s m = s (m+1) := (Ordinal.typein BTBMS.Std.lt).injective a
    have q := congrArg (fun a : BTBMS.Std => (enc a.val).columns.length) eq
    rw [u,u,(props _ _).2.1,(props _ _).2.1] at q;omega
  have bound (m : ℕ) : zetaLimit^[m] a < rk w (s (m*2)) := by
    induction m with
    | zero =>
      apply (h.trans l).trans_le
      apply path_le;apply R4Prefix.columns (generated_of_std (s _).property)
      rw [u,Nat.zero_mul,blocks,source,base,pair,show enc (point (n+2)).val = limitChild (n+3) from enc_seed (n+3)]
      exact (List.prefix_append ..).trans (List.prefix_append ..)
    | succ m ih =>
      obtain ⟨p,d,r⟩ := props n (m*2)
      rw [←u] at p d r
      rw [Function.iterate_succ_apply',Nat.succ_mul]
      exact (limit_bound w _ (s (m*2+1)) p d r (by rw [u,u,blocks]) ih).trans_lt (lt _)
  apply lt_of_le_of_lt _ (Ordinal.typein_lt_type BTBMS.Std.lt ⟨z,v⟩)
  apply Ordinal.iSup_le
  intro m
  apply ((bound m).trans (lt _)).le.trans
  apply path_le w _ ⟨z,v⟩;change Path _ (enc z);rw [e,u]
  exact .single ⟨by simp [double,mark],m*2,read_double n _⟩

#print axioms strict
end R5Pos.Iter
