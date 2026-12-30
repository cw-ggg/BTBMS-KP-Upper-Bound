import R5PosDeepBlock
/-! 将非空末列的每一原始展开搬到种子之后。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
namespace R5Pos.Deep
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope
variable {x a b y h : Expr} {c d : Column} {i r n k s t j : ℕ} {A T : Stack} {f : Focus}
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

theorem keep_low (h : c ≠ .nil) (e : f.below = .nil) :
    retain f.root (f.tail-f.root) c.entries f.below.entries ≠ [] := by
  have q : c.entries ≠ [] := fun a => h (column_eq a)
  rw [e,Column.entries];generalize c.entries = l at q ⊢
  cases l with
  | nil => contradiction
  | cons => rw [retain];simp

def Guard (k : ℕ) (x : Expr) : Prop := ∀ f, locate k x = some f → f.special = false →
    k < f.root → f.root ≤ k + x.columns.length →
    Full (Expr.ofColumns (x.columns.drop (f.root-k))) ∧ (f.below = .nil → f.level = 0) ∧
    (f.level = 0 → Expr.ofColumns (x.columns.drop (f.root-k)) ≠ .nil)

theorem guard_zero (g : Generated x) : Guard 0 x := by
  intro f l e p u
  rw [Nat.zero_add] at u
  exact strip_props g l e p u

theorem loc_inv (l : locate (k+2) (sh x) = some f) (p : k+2 < f.root) :
    ∃ a, locate k x = some a ∧ f = move a := by
  cases x with
  | nil => cases l
  | snoc b c =>
    cases c with
    | nil => cases l
    | snoc c v h =>
      rw [sh,raise,raiseColumn,locate,raise_len,
        show k+2+b.columns.length+1=k+b.columns.length+1+2 by omega,loc_sh h _ (by omega)] at l
      rw [locate]
      cases q : locate (k+b.columns.length+1) h with
      | some a => rw [q] at l;exact ⟨_,rfl,(Option.some.inj l).symm⟩
      | none =>
        rw [q] at l
        obtain rfl := Option.some.inj l
        change k+2 < v+2 at p
        refine ⟨_,rfl,?_⟩
        simp [move,bump,show v ≠ k by omega]

theorem guard_step (g : Guard k x) : Guard (k+2) (sh x) := by
  intro f l e p u
  obtain ⟨b,q,rfl⟩ := loc_inv l p
  simp only [move,raise_len] at p u
  obtain ⟨a,c,d⟩ := g b q e (by omega) (by omega)
  rw [move,Nat.add_sub_add_right,sh,raised_columns,← List.map_drop,shift_columns]
  refine ⟨?_,fun h => c ((sc_nil _).mp h),fun v h => d v ((sh_nil _).mp h)⟩
  intro y m
  rw [sh,raised_columns] at m
  obtain ⟨w,t,rfl⟩ := List.mem_map.mp m
  exact fun v => a _ t ((sc_nil _).mp v)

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
    have nv : retain (f.root+2) (f.tail-f.root) (dc d).entries (sc f.below).entries = [(1,.nil)] := by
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

theorem refine_ne (c : Column) (v : ℕ) (l : List Expr) (n : c ≠ .nil ∨ l ≠ []) :
    TBMS.Floor.refine c v l ≠ .nil := by
  induction l generalizing c with
  | nil => exact n.resolve_right (not_not.mpr rfl)
  | cons _ l ih => exact ih _ (.inl (by simp))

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

def weave (b : Expr) (k : ℕ) (x : Expr) := extend b (raise 0 (k*2) x)

theorem even_step {v : ℕ} (len : b.columns.length = (k+1)*2) (g : Generated (x.snoc (c.snoc v h)))
    (w : Raw.fs (x.snoc (c.snoc v h)) n = some y) :
    Raw.fs (weave b k (x.snoc (c.snoc v h))) n = some (weave b k y) := by
  let z := x.snoc (c.snoc v h)
  have t (j : ℕ) : Guard (j*2) (raise 0 (j*2) z) ∧
      run (j*2) (raise 0 (j*2) z) n = some (raise 0 (j*2) y) := by
    induction j with
    | zero => rw [Nat.zero_mul,fixed0,fixed0];exact ⟨guard_zero g,w⟩
    | succ j ih =>
      rw [Nat.succ_mul,←Tower.shift_twice,←Tower.shift_twice]
      have a := run_sh _ (by simp [z,raise]) .nil _ _ (j*2+2) _ rfl ih.2
      rw [nil_app,nil_app] at a
      exact ⟨guard_step ih.1,a⟩
  have q := t k
  simp only [z,raise,raiseColumn] at q
  rw [weave,weave,raise,raiseColumn]
  rw [Nat.succ_mul] at len
  exact live_step len q.1 q.2
end R5Pos.Deep
