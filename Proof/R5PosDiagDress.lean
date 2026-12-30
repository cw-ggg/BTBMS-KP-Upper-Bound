import R5PosDiagWindow
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace R5Pos.Vertical
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep
open scoped Ordinal
open OrdinalBridge.TbmsLower (phi phi_normal phi_pos_eq lower)
variable {x a b y h : Expr} {c d : Column} {f : Focus} {m n v i j k r q : ℕ} {w : GlobalWO} {θ : Ordinal.{0}}
def dc : Column → Column
  | .nil => head 2 .nil
  | .snoc c v h => sc (c.snoc v h)

def dress (a : Expr) := Expr.ofColumns (a.columns.map dc)

theorem dressed (a : Expr) : (dress a).columns = a.columns.map dc := TBMSY.Band.list_columns _

theorem ds (a : Expr) (c : Column) : dress (a.snoc c) = (dress a).snoc (dc c) := by
  apply cols_inj;rw [dressed,Expr.columns,List.map_append,Expr.columns,dressed];rfl

theorem dn (e : c ≠ .nil) : dc c = sc c := by cases c <;> first | contradiction | rfl

theorem full_shift (u : Full b) : dress b = sh b := by
  apply cols_inj;rw [dressed,sh,raised_columns];exact List.map_congr_left (fun c m => dn (u c m))

theorem retained_empty (r m : ℕ) (h : c ≠ .nil) : retain r m (head 2 .nil).entries (sc c).entries = [] := by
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
    loop (move f) (sh a) [(2,.nil)] j n = (loop f a [] j n).map dc := by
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
def extend (b x : Expr) := b.append (dress x)

theorem ext_snoc (b a : Expr) (c : Column) : extend b (a.snoc c) = (extend b a).snoc (dc c) := by
  rw [extend,ds,Expr.append_snoc];rfl

theorem ext_len (e : b.columns.length = k+2) (x : Expr) : (extend b x).columns.length = x.columns.length+(k+2) := by
  rw [extend,Expr.columns_append,List.length_append,dressed,List.length_map,e,Nat.add_comm]

theorem rep_ext (b x : Expr) (c : Column) (v : ℕ) (h : Expr) (d : ℕ) (l : List Column) :
    replace 0 0 (l.map (if d = 0 then dc else sc)) d (extend b (x.snoc (c.snoc v h))) =
    extend b (replace 0 0 l d (x.snoc (c.snoc v h))) := by
  cases d with
  | zero =>
    rw [ext_snoc,replace,replace,fixed0,fixed0,if_pos rfl]
    apply cols_inj
    simp only [extend,TBMSY.Band.list_columns,Expr.columns_append,dressed,List.map_append,List.append_assoc]
  | succ d =>
    rw [ext_snoc,dc,sc,raiseColumn,replace,replace,ext_snoc,dc,sc,raiseColumn,if_neg (by omega),shift_fresh]
    simp [fixed0,fixedCol,bump]

theorem splice_ext {v : ℕ} (len : b.columns.length = k+2) (g : Guard k (x.snoc (c.snoc v h)))
    (l : locate k (x.snoc (c.snoc v h)) = some f) (e : f.special = false)
    (w : splice k (x.snoc (c.snoc v h)) f n = some y) :
    splice 0 (extend b (x.snoc (c.snoc v h))) (move f) n = some (extend b y) := by
  let z := x.snoc (c.snoc v h)
  rw [splice] at w
  split at w
  · contradiction
  rename_i good
  obtain ⟨u,plain,a⟩ := g f l e (by omega) (by omega)
  let d := z.columns[f.root-k-1]?.getD .nil
  let after := Expr.ofColumns (z.columns.drop (f.root-k))
  have p : 0 < f.root := by omega
  have bound : f.root-k-1 < z.columns.length := by dsimp only [z];omega
  have ix : (extend b z).columns[f.root+2-1]?.getD .nil = dc d := by
    rw [extend,Expr.columns_append,List.getElem?_append_right (by omega),len,
      show f.root+2-1-(k+2)=f.root-k-1 by omega,dressed,List.getElem?_map,List.getElem?_eq_getElem bound]
    simp [d,List.getElem?_eq_getElem bound]
  have aft : Expr.ofColumns ((extend b z).columns.drop (f.root+2)) = sh after := by
    rw [extend,Expr.columns_append,List.drop_append,List.drop_eq_nil_of_le (by omega),len,List.nil_append,
      Nat.add_sub_add_right,dressed,← List.map_drop,← full_shift (b:=after) u,dress,TBMSY.Band.list_columns]
  rw [splice,if_neg (by simp only [move,ext_len len];omega)]
  simp only [move,Nat.sub_zero,Nat.add_sub_add_right] at w ⊢
  rw [ix,aft]
  split at w
  · contradiction
  rename_i ok
  rw [← Option.some.inj w,← rep_ext]
  by_cases emp : d = .nil ∧ f.below = .nil
  · have zw := plain emp.2
    have nu : retain f.root (f.tail-f.root) ((x.snoc (c.snoc v h)).columns[f.root-k-1]?.getD .nil).entries f.below.entries = [] := by
      change retain _ _ d.entries _ = _
      rw [emp.1,Column.entries,retain]
    have nv : retain (f.root+2) (f.tail-f.root) (dc d).entries (sc f.below).entries = [(2,.nil)] := by
      rw [emp.1,emp.2];simp [dc,head,Column.entries,sc,raiseColumn,retain]
    rw [nu,nv,if_neg (by simp),if_pos zw]
    exact congrArg some (congrArg (fun m => replace 0 0 m f.level (extend b z)) (loop_empty after u (a zw) f zw emp.2 0 n))
  have alt := not_and_or.mp emp
  rw [retain_dc _ _ d _ alt,if_neg (by simpa only [sh_nil,List.map_eq_nil_iff] using ok)]
  let L := retain f.root (f.tail-f.root) d.entries f.below.entries
  have b0 : f.below ≠ .nil ∨ L ≠ [] := by
    by_cases he : f.below = .nil
    · exact .inr (keep_low (alt.resolve_right (not_not.mpr he)) he)
    exact .inl he
  have ll : loop (move f) (sh after) (L.map se) 0 n =
      (loop f after L 0 n).map (if f.level = 0 then dc else sc) := by
    rw [loop_sh];split
    · rename_i zw;exact (loop_live after u (a zw) f zw L b0 0 n).symm
    rfl
  exact congrArg some (congrArg (fun m => replace 0 0 m f.level (extend b z)) ll)

theorem live_step {v : ℕ} (len : b.columns.length = k+2) (g : Guard k (x.snoc (c.snoc v h)))
    (w : run k (x.snoc (c.snoc v h)) n = some y) :
    Raw.fs (extend b (x.snoc (c.snoc v h))) n = some (extend b y) := by
  let t := x.snoc (c.snoc v h)
  have eq : extend b t = (extend b x).snoc ((sc c).snoc (v+2) (sh h)) := by rw [show t = x.snoc (c.snoc v h) from rfl,ext_snoc];rfl
  let i := k + x.columns.length + 1
  have u : 0 + (extend b x).columns.length + 1 = i+2 := by rw [ext_len len];dsimp [i];omega
  rw [run] at w
  rw [Raw.fs,eq,run,u,loc_sh _ _ (by dsimp [i];omega)]
  cases q : locate (k + x.columns.length + 1) h with
  | none =>
    rw [q] at w
    rw [←eq]
    exact splice_ext len g (f:=⟨v,i,c,0,false⟩) (by
      have pos : k < v := by by_contra! t;simp [splice,t] at w
      rw [locate,q];simp [i,show v ≠ k by omega]) rfl w
  | some f =>
    rw [q] at w
    simp only [Option.map_some,move,sc_nil,Nat.add_lt_add_iff_right]
    simp only at w
    by_cases a : f.special = true ∧ f.level = 0
    · rw [if_pos a] at w
      rw [if_pos a,← Option.some.inj w,drop_sh,← List.map_replicate,refine_sh,ext_snoc,dn (refine_ne _ _ _ ?_)]
      by_cases e : c = .nil
      · right;simp [e]
      exact .inl e
    rw [if_neg a] at w ⊢
    by_cases r : f.special = true ∨ i < f.root
    · rw [if_pos r] at w ⊢
      obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp w
      have nh : h ≠ .nil := by intro e;subst h;cases q
      have st := run_sh h nh .nil z i (i+2) n rfl hz
      rw [nil_app,nil_app] at st
      rw [st,ext_snoc];rfl
    rw [if_neg r] at w
    rw [if_neg r,←eq]
    exact splice_ext len g (f:=above f) (by rw [locate,q])
      (Bool.eq_false_iff.mpr (not_or.mp r).1) w

theorem remove (len : b.columns.length = k+2) (w : Raw.fs (extend b (x.snoc (c.snoc v h))) n = some (extend b y))
    (pv : k < v) (pos : ∀ g, locate (k+x.columns.length+1) h = some g → k < g.root) : run (k+2) (dress (x.snoc (c.snoc v h))) n = some (dress y) := by
  let t := dress (x.snoc (c.snoc v h))
  have nt : t ≠ .nil := by simp [t,ds]
  change run 0 (b.append t) n = some (b.append (dress y)) at w
  have e : t = (dress x).snoc ((sc c).snoc (v+2) (sh h)) := ds x _
  let i := k+2 + (dress x).columns.length + 1
  rw [e,Expr.append_snoc,run,Expr.columns_append,List.length_append,len,Nat.zero_add] at w
  change run (k+2) t n = _
  rw [e,run]
  cases q : locate (k+2+(dress x).columns.length+1) (sh h) with
  | none =>
    rw [q] at w
    simp only at w ⊢
    rw [← e]
    rw [← Expr.append_snoc,←e] at w
    exact Iter.remove_splice len nt (f:=⟨v+2,i,sc c,0,false⟩) (by dsimp;omega) w
  | some f =>
    rw [q] at w
    simp only at w ⊢
    split at w
    · rename_i a;rw [if_pos a]
      rw [←Expr.append_snoc] at w
      exact Iter.cancel (Option.some.inj w)
    rename_i a;rw [if_neg a]
    split at w
    · rename_i u;rw [if_pos u]
      obtain ⟨z,l,r⟩ := Option.map_eq_some_iff.mp w
      rw [l,Option.map_some]
      rw [←Expr.append_snoc] at r
      exact Iter.cancel r
    rw [← e]
    rename_i u;rw [if_neg u]
    rw [←Expr.append_snoc,←e] at w
    rw [show k+2+(dress x).columns.length+1 = k+(dress x).columns.length+1+2 by omega,loc_sh _ _ (by omega)] at q
    obtain ⟨g,l,rfl⟩ := Option.map_eq_some_iff.mp q
    rw [dressed,List.length_map] at l
    have gp := pos g l
    exact Iter.remove_splice len nt (f:=above (move g)) (by dsimp [above,move];omega) w


#print axioms live_step
end R5Pos.Vertical
