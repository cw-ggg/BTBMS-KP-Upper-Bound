import R5PosTower
/-! 外层空列替换。根至尾之间没有空列，跨层拼接的底部非空。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
namespace R5Pos.Deep
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope
variable {x a b y h : Expr} {c d : Column} {i r n k s t j : ℕ} {A T : Stack} {f : Focus}

def dc : Column → Column
  | .nil => head 1 .nil
  | .snoc c v h => sc (c.snoc v h)

def dress (a : Expr) := Expr.ofColumns (a.columns.map dc)

theorem dressed (a : Expr) : (dress a).columns = a.columns.map dc := TBMSY.Band.list_columns _

theorem ds (a : Expr) (c : Column) : dress (a.snoc c) = (dress a).snoc (dc c) := by
  apply cols_inj;rw [dressed,Expr.columns,List.map_append,Expr.columns,dressed];rfl

theorem dn (e : c ≠ .nil) : dc c = sc c := by cases c <;> first | contradiction | rfl

def Full (b : Expr) := ∀ c ∈ b.columns, c ≠ .nil

theorem full_shift (u : Full b) : dress b = sh b := by
  apply cols_inj;rw [dressed,sh,raised_columns];exact List.map_congr_left (fun c m => dn (u c m))

theorem full_stack {b : Expr} (p : 0 < i) (u : top A i b i) : Full b := by
  cases b with
  | nil => simp [Full,Expr.columns]
  | snoc b c =>
    obtain ⟨l,h⟩ := on_stack u le_rfl
    intro d m
    rcases List.mem_append.mp m with v|v
    · exact full_stack p h d v
    obtain rfl := List.mem_singleton.mp v
    rintro rfl; exact (not_le.mpr p) l
theorem full_route (p : 0 < i) (u : Route A 0 i b j s t T (d.snoc r .nil)) (a : T i) : Full b := by
  cases u with
  | stop =>
    intro c m
    rcases List.mem_append.mp m with v|v
    · exact full_stack p a c v
    obtain rfl := List.mem_singleton.mp v; simp
  | dive u => exact full_stack p (inherited u (by omega) a).1

theorem strip_props (g : Generated x) (l : locate 0 x = some f) (e : f.special = false)
    (p : 0 < f.root) (u : f.root ≤ x.columns.length) :
    Full (Expr.ofColumns (x.columns.drop f.root)) ∧ (f.below = .nil → f.level = 0) ∧
    (f.level = 0 → Expr.ofColumns (x.columns.drop f.root) ≠ .nil) := by
  have o := generated_ok g
  obtain ⟨s,T,v,q⟩ := found o l
  have i : f.root-1 < x.columns.length := by omega
  obtain ⟨b,len,eq⟩ := decomp x i
  rw [show f.root-1+1=f.root by omega] at eq
  rw [eq] at v o
  have w := prepare (P:=f) o v (fun h => Bool.noConfusion (e.symm.trans (q.mpr h))) (by omega)
  refine ⟨?_,fun h => (w.plain h).1,?_⟩
  · by_cases h : Expr.ofColumns (x.columns.drop f.root) = .nil
    · simp [h,Full,Expr.columns]
    exact full_route p (w.past h) w.key
  intro z h
  obtain ⟨j,_,_,_,v,_⟩ := w.inside h
  omega

theorem retained_empty (r m : ℕ) (h : c ≠ .nil) : retain r m (head 1 .nil).entries (sc c).entries = [] := by
  have ne : (sc c).entries ≠ [] := fun e => h ((sc_nil _).mp (column_eq e))
  generalize (sc c).entries = l at ne ⊢
  cases l with
  | nil => contradiction
  | cons a l =>
    simp only [head,Column.entries,List.nil_append,retain,raise,TBMS.Native.cmp,expr_comparators,Expr.columns,List.map_nil]
    cases a.2.columns <;> simp [lexRun]

theorem retain_dc (r m : ℕ) (c d : Column) (e : c ≠ .nil ∨ d ≠ .nil) :
    retain (r+2) m (dc c).entries (sc d).entries = (retain r m c.entries d.entries).map se := by
  by_cases h : c = .nil
  · subst c;rw [dc,retained_empty _ _ (e.resolve_left (not_not.mpr rfl)),Column.entries,retain,List.map_nil]
  rw [dn h,sc,raised_entries,raised_entries,retain_sh]
theorem map_full (u : Full a) (r n : ℕ) :
    (raise r n a).columns.map dc = (raise r n a).columns.map sc := by
  apply List.map_congr_left
  intro c m
  rw [raised_columns] at m
  obtain ⟨d,vv,rfl⟩ := List.mem_map.mp m
  apply dn
  have v := u d vv
  cases d <;> simp_all [raiseColumn]

theorem of_nonempty {l : List Entry} (p : l ≠ []) : Column.ofEntries l ≠ .nil := by
  intro e;have := entries_of_list l;rw [e] at this;exact p this.symm

theorem loop_live (a : Expr) (u : Full a) (ne : a ≠ .nil) (f : Focus) (z : f.level = 0)
    (l : List Entry) (p : f.below ≠ .nil ∨ l ≠ []) (j n : ℕ) :
    (loop f a l j n).map dc = (loop f a l j n).map sc := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [loop,prepend,if_neg ne,List.map_cons,List.map_cons]
    apply congrArg₂ List.cons
    · apply dn;apply of_nonempty
      simp only [ne_eq,List.append_eq_nil_iff,List.map_eq_nil_iff]
      exact fun h => p.elim (fun v => v (column_eq h.1)) (fun v => v h.2)
    cases a with
    | nil => contradiction
    | snoc a c =>
      rw [z,replace,TBMSY.Band.list_columns,List.map_append,List.map_append,ih,map_full (a:=a)
        (fun d m => u d (List.mem_append_left _ m))]

theorem loop_empty (a : Expr) (u : Full a) (ne : a ≠ .nil) (f : Focus) (z : f.level = 0)
    (p : f.below = .nil) (j n : ℕ) :
    loop (move f) (sh a) [(1,.nil)] j n = (loop f a [] j n).map dc := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [loop,loop,prepend,prepend,if_neg ne,if_neg (fun h => ne ((sh_nil _).mp h)),ih]
    cases a with
    | nil => contradiction
    | snoc a c =>
      simp only [move,p,z,sc,raiseColumn,Column.entries,List.map_nil,List.nil_append,List.map_cons,raise,
        Nat.add_sub_add_right,sh,replace,TBMSY.Band.list_columns,List.map_append]
      rw [map_full (a:=a) (fun d m => u d (List.mem_append_left _ m)),commute,sh,raised_columns];rfl
end R5Pos.Deep
