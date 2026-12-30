import R5PosDouble

/-! 两列平移与普通展开中的扫描及回填相容。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
namespace R5Pos
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
abbrev sh := raise 0 2
abbrev sc := raiseColumn 0 2
abbrev se := raised 0 2

theorem lex_map {A : Type} (c : A → A → Ordering) (f : A → A) (xs ys : List A)
    (h : ∀ x ∈ xs, ∀ y, c (f x) (f y) = c x y) :
    lexRun ((xs.map f).map c) (ys.map f) = lexRun (xs.map c) ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a xs ih =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      simp only [List.map_cons,lexRun,h a List.mem_cons_self,ih ys (fun _ l => h _ (List.mem_cons_of_mem _ l))]

theorem compare_sh (x y : Expr) : TBMS.Native.cmp (sh x) (sh y) = TBMS.Native.cmp x y := by
  have p (c : Column) (hc : ∀ t ∈ c.entries, ∀ z, TBMS.Native.cmp (sh t.2) (sh z) = TBMS.Native.cmp t.2 z) (d : Column) :
      columnCmp (sc c) (sc d) = columnCmp c d := by
    rw [columnCmp,column_comparators,sc,raised_entries,raised_entries,columnCmp,column_comparators]
    apply lex_map
    intro a u b
    have e : compare (a.1+2) (b.1+2) = compare a.1 b.1 := by
      rcases Nat.lt_trichotomy a.1 b.1 with l|l|l
      · rw [Nat.compare_eq_lt.mpr l,Nat.compare_eq_lt.mpr (by omega)]
      · simp [l]
      rw [Nat.compare_eq_gt.mpr l,Nat.compare_eq_gt.mpr (by omega)]
    simp only [entryCmp,raised,bump,Nat.not_lt_zero,if_false,e,show TBMS.Native.cmp (raise 0 2 a.2) (raise 0 2 b.2) = _ from hc a u b.2]
  rw [TBMS.Native.cmp,expr_comparators,sh,raised_columns,raised_columns,TBMS.Native.cmp,expr_comparators]
  apply lex_map
  refine Expr.rec (motive_1 := fun a => ∀ c ∈ a.columns, ∀ d, columnCmp (sc c) (sc d) = columnCmp c d)
    (motive_2 := fun c => ∀ t ∈ c.entries, ∀ z, TBMS.Native.cmp (sh t.2) (sh z) = TBMS.Native.cmp t.2 z)
    (by simp [Expr.columns]) ?_ (by simp [Column.entries]) ?_ x
  · intro a c h k t u
    rcases List.mem_append.mp u with v|v
    · exact h _ v
    exact p _ (List.mem_singleton.mp v ▸ k)
  intro c i h u k t w
  rcases List.mem_append.mp w with v|v
  · exact u _ v
  obtain rfl := List.mem_singleton.mp v
  intro z
  rw [TBMS.Native.cmp,expr_comparators,sh,raised_columns,raised_columns,TBMS.Native.cmp,expr_comparators]
  exact lex_map _ _ _ _ k

variable {r n k : ℕ}

mutual
  theorem commute (r n : ℕ) (x : Expr) : raise (r+2) n (sh x) = sh (raise r n x) := by
    cases x with
    | nil => rfl
    | snoc x c => rw [sh,raise,raise,commute r n x,commute_c r n c,raise,sh,raise]
  theorem commute_c (r n : ℕ) (c : Column) : raiseColumn (r+2) n (sc c) = sc (raiseColumn r n c) := by
    cases c with
    | nil => rfl
    | snoc c v h =>
      rw [sc,raiseColumn,raiseColumn,commute r n h,commute_c r n c,raiseColumn,sc,raiseColumn]
      simp only [bump,Nat.not_lt_zero,if_false];split_ifs <;> first | rfl | congr 1; omega
end

theorem shift_entries (l : List Entry) : Column.ofEntries (l.map se) = sc (.ofEntries l) :=
  column_eq (by rw [entries_of_list,sc,raised_entries,entries_of_list])

theorem shift_columns (l : List Column) : Expr.ofColumns (l.map sc) = sh (.ofColumns l) :=
  Scope.cols_inj (by rw [TBMSY.Band.list_columns,sh,raised_columns,TBMSY.Band.list_columns])

theorem retain_sh (r n : ℕ) (l t : List Entry) :
    retain (r+2) n (l.map se) (t.map se) = (retain r n l t).map se := by
  match l,t with
  | [],_ => rw [List.map_nil,retain,retain,List.map_nil]
  | _::_,[] => rw [List.map_cons,List.map_nil,retain,retain,List.map_cons]
  | a::l,b::t =>
    rw [List.map_cons,List.map_cons,retain,retain]
    change (match TBMS.Native.cmp (raise (r+2) n (sh a.2)) (sh b.2) with | .lt => _ | .eq => _ | .gt => _) = _
    rw [commute,compare_sh]
    cases TBMS.Native.cmp (raise r n a.2) b.2 with
    | lt => exact retain_sh r n l (b::t)
    | eq => exact retain_sh r n l t
    | gt => exact retain_sh r n (a::l) t
termination_by l.length + t.length

theorem shift_replace (r n : ℕ) (cs : List Column) (d : ℕ) (x : Expr) :
    replace (r+2) n (cs.map sc) d (sh x) = sh (replace r n cs d x) := by
  induction d generalizing x with
  | zero =>
    cases x with
    | nil => rfl
    | snoc x c =>
      rw [sh,raise,replace,commute,replace]
      exact (congrArg Expr.ofColumns (by rw [sh,raised_columns,←List.map_append])).trans (shift_columns _)
  | succ d ih =>
    cases x with
    | nil => rfl
    | snoc x c =>
      cases c with
      | nil => rw [sh,raise,raiseColumn,replace,commute,replace,raise];rfl
      | snoc c v h =>
        rw [sh,raise,raiseColumn,replace,commute,commute_c,ih,replace,raise,raiseColumn]
        have q : bump (r+2) n (bump 0 2 v) = bump 0 2 (bump r n v) := by
          unfold bump;split_ifs <;> omega
        rw [q]

theorem shift_fresh (cs : List Column) (d : ℕ) (x : Expr) :
    replace 0 0 (cs.map sc) d (sh x) = sh (replace 0 0 cs d x) := by
  rw [←shift_replace]
  have e (w : List Column) (z : Expr) : replace 0 0 w d z = replace 2 0 w d z := by
    induction d generalizing z with
    | zero => cases z <;> simp [replace,fixed0]
    | succ d ih => cases z with
      | nil => rfl
      | snoc z c => cases c <;> simp [replace,fixed0,fixedCol,bump,ih]
  exact e ..

theorem high_sh (r n d : ℕ) (cs : List Column) (l : List Entry) :
    insertHigh (r+2) n d (cs.map sc) (l.map se) = (insertHigh r n d cs l).map se := by
  rw [insertHigh,shift_entries,insertHigh]
  cases Column.ofEntries l with
  | nil => rfl
  | snoc c v h =>
    rw [sc,raiseColumn]
    simp only [raised_entries,List.map_append,List.map_cons,List.map_nil,List.map_map,shift_replace]
    have w (a : Entry) : raise (r+2) n (se a).2 = sh (raise r n a.2) := commute ..
    simp only [Function.comp_def,w];rfl

def move (f : Focus) : Focus := ⟨f.root+2,f.tail+2,sc f.below,f.level,f.special⟩

theorem se_commute (r n : ℕ) (a : Entry) : raised (r+2) n (se a) = se (raised r n a) := by
  exact Prod.ext (by simp only [se,raised,bump]; split_ifs <;> omega) (commute r n a.2)

theorem sh_nil (a : Expr) : sh a = .nil ↔ a = .nil := by cases a <;> simp [sh,raise]
theorem sc_nil (a : Column) : sc a = .nil ↔ a = .nil := by cases a <;> simp [sc,raiseColumn]

theorem prepend_sh (f : Focus) (a : Expr) (l : List Entry) (j : ℕ) (cs : List Column) :
    prepend (move f) (sh a) (l.map se) j (cs.map sc) = (prepend f a l j cs).map sc := by
  have e : ∀ r n, ((sc f.below).entries.map (raised (r+2) n)) = ((f.below.entries.map (raised r n)).map se) := by
    intro r n
    rw [sc,raised_entries,List.map_map,List.map_map]
    exact List.map_congr_left (fun _ _ => se_commute ..)
  simp only [prepend,move,Nat.add_sub_add_right,sh_nil,e,high_sh]
  by_cases u : a = .nil
  · rw [if_pos u,if_pos u,←List.map_append,shift_entries];rfl
  rw [if_neg u,if_neg u,List.map_cons,shift_replace,sh,raised_columns]
  congr 2
  rw [←shift_entries,List.map_append]
  congr 2
  rw [List.map_map,List.map_map]
  exact List.map_congr_left (fun _ _ => Prod.ext rfl (commute ..))

theorem loop_sh (f : Focus) (a : Expr) (l : List Entry) (j n : ℕ) :
    loop (move f) (sh a) (l.map se) j n = (loop f a l j n).map sc := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => rw [loop,loop,ih,prepend_sh]
end R5Pos
