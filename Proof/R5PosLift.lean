import R5PosMove

/-! 固定任意两列前缀，余段的每步真实展开独立地发生。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
namespace R5Pos
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
variable {b x y h : Expr} {i r n k j : ℕ} {c : Column} {f : Focus}

theorem loc_sh (x : Expr) (k : ℕ) (pos : 0 < k) :
    locate (k+2) (sh x) = (locate k x).map move := by
  match x with
  | .nil => rfl
  | .snoc b .nil => rfl
  | .snoc b (.snoc c v h) =>
    rw [sh,raise,raiseColumn,locate,locate,Scope.raise_len,
      show k+2+b.columns.length+1=k+b.columns.length+1+2 by omega,loc_sh h _ (by omega)]
    cases locate (k+b.columns.length+1) h with
    | some f => rfl
    | none =>
      have e : raiseColumn 0 2 c = .nil ↔ c = .nil := sc_nil _
      have a : raise 0 2 h = .nil ↔ h = .nil := sh_nil _
      simp [bump,a,e,pos,move]

theorem put_sh (b : Expr) (cs : List Column) (d : ℕ) (nx : x ≠ .nil) :
    replace 0 0 (cs.map sc) d (b.append (sh x)) = b.append (sh (replace 0 0 cs d x)) := by
  rw [←shift_fresh]
  cases x with
  | nil => contradiction
  | snoc x c =>
    rw [sh,raise,Expr.append_snoc]
    cases d with
    | zero =>
      rw [replace,fixed0,replace,fixed0]
      exact Scope.cols_inj (by simp only [TBMSY.Band.list_columns,Expr.columns_append,List.append_assoc])
    | succ d => cases c <;> simp [raiseColumn,replace,fixed0,Expr.append_snoc]

theorem splice_sh (nx : x ≠ .nil) (e : j+b.columns.length=k+2) (g : splice k x f n = some y) :
    splice j (b.append (sh x)) (move f) n = some (b.append (sh y)) := by
  rw [splice] at g
  split at g
  · contradiction
  rename_i good
  have sub : f.root + 2 - j - 1 - b.columns.length = f.root-k-1 := by omega
  have sub' : f.root + 2 - j - b.columns.length = f.root-k := by omega
  have idx : ((b.append (sh x)).columns[f.root+2-j-1]?.getD .nil) =
      sc (x.columns[f.root-k-1]?.getD .nil) := by
    rw [Expr.columns_append,List.getElem?_append_right (by omega),sub,sh,raised_columns,List.getElem?_map]
    cases x.columns[f.root-k-1]? <;> rfl
  have aft : Expr.ofColumns ((b.append (sh x)).columns.drop (f.root+2-j)) =
      sh (.ofColumns (x.columns.drop (f.root-k))) := by
    rw [Expr.columns_append,List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append,sub',
      sh,raised_columns,←List.map_drop,shift_columns]
  rw [splice,if_neg (by simp only [move,Expr.columns_append,List.length_append,Scope.raise_len];omega)]
  dsimp only [move] at *
  rw [idx,aft,Nat.add_sub_add_right]
  have scs (v : Column) : (sc v).entries = v.entries.map se := raised_entries ..
  rw [scs,scs,retain_sh]
  split at g
  · contradiction
  rename_i hv
  rw [if_neg (by simpa only [sh_nil,List.map_eq_nil_iff] using hv)]
  rw [←Option.some.inj g]
  change some (replace 0 0 (loop (move f) _ _ 0 n) _ _) = _
  rw [loop_sh,put_sh b _ _ nx]

theorem refine_sh (c : Column) (v : ℕ) (l : List Expr) :
    TBMS.Floor.refine (sc c) (v+2) (l.map sh) = sc (TBMS.Floor.refine c v l) := by
  induction l generalizing c with
  | nil => rfl
  | cons h t ih => exact ih (c.snoc v h)

theorem drop_sh (x : Expr) : dropLast (sh x) = sh (dropLast x) := by cases x <;> rfl

theorem run_sh (x : Expr) (nx : x ≠ .nil) (b y : Expr) (k j n : ℕ) (e : j+b.columns.length=k+2)
    (g : run k x n = some y) : run j (b.append (sh x)) n = some (b.append (sh y)) := by
  match x with
  | .nil => contradiction
  | .snoc p .nil =>
    rw [run] at g
    rw [←Option.some.inj g,sh,raise,raiseColumn,Expr.append_snoc];rfl
  | .snoc p (.snoc c v h) =>
    let a := p.snoc (c.snoc v h)
    have t : b.append (sh a) = (b.append (sh p)).snoc ((sc c).snoc (v+2) (sh h)) := by
      rw [show a=p.snoc _ by rfl,sh,raise,Expr.append_snoc];rfl
    let l := k+p.columns.length+1
    have u : j+(b.append (sh p)).columns.length+1=l+2 := by
      rw [Expr.columns_append,List.length_append,Scope.raise_len];dsimp [l];omega
    rw [run] at g
    rw [t,run,u,loc_sh _ l (by dsimp [l];omega)]
    cases q : locate (k+p.columns.length+1) h with
    | none =>
      rw [q] at g
      rw [←t]
      exact splice_sh nx e (f:=⟨v,l,c,0,false⟩) g
    | some f =>
      rw [q] at g
      simp only [Option.map_some,move,sc_nil,Nat.add_lt_add_iff_right]
      simp only at g
      by_cases u : f.special = true ∧ f.level = 0
      · rw [if_pos u] at g
        rw [if_pos u,←Option.some.inj g,drop_sh,←List.map_replicate,refine_sh,sh,raise,Expr.append_snoc]
      rw [if_neg u] at g ⊢
      by_cases w : f.special = true ∨ l < f.root
      · rw [if_pos w] at g ⊢
        obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp g
        have nh : h ≠ .nil := by intro eq;subst h;cases q
        have st := run_sh h nh .nil z l (l+2) n rfl hz
        rw [nil_app,nil_app] at st
        rw [st,sh,raise,raiseColumn,Expr.append_snoc];rfl
      rw [if_neg w] at g ⊢
      rw [←t]
      exact splice_sh nx e (f:=above f) g

end R5Pos
