import R5PosZetaSeed
/-! 指向前级控制式的单头产生任意多份前级控制列。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
namespace R5Pos.Zeta
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep
open scoped Ordinal
variable {x b y h : Expr} {c : Column} {n v i k : ℕ}

def roof (i : ℕ) (x : Expr) := mark (x.columns.length+1) (control i x)

noncomputable def row (i : ℕ) (x : Expr) : ℕ → Expr
  | 0 => x
  | m+1 => control i (row i x m)

theorem read_guard (x : Expr) (m : ℕ) : Raw.fs (roof i x) m = some (row i x (m+1)) := by
  let r0 := x.columns.length+1
  let f : Focus := ⟨r0,r0+1,.nil,0,false⟩
  let a := single (head r0 .nil)
  let r := (head (slot i) .nil).snoc 1 .nil
  have q (j k : ℕ) : loop f a [(slot i,.nil),(1,.nil)] j k = List.replicate k r := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      rw [loop,prepend,if_neg (by simp [a,single])]
      simp [f,a,r,head,single,raise,replace,TBMSY.Band.list_columns,
        Expr.columns,Column.entries,Column.ofEntries,List.replicate_succ] at ih ⊢
      exact ih _
  have y : Raw.fs (roof i x) m = some (replace 0 0 (loop f a [(slot i,.nil),(1,.nil)] 0 m) 0 (roof i x)) := by
    rw [roof,mark,Raw.fs,head,run,locate,Nat.zero_add,show (control i x).columns.length = r0 by simp [r0,control,Expr.columns]]
    change splice 0 _ f _ = _
    rw [splice,if_neg (by simp only [f,r0,control,Expr.columns,List.length_append,List.length_singleton];omega)]
    have y : ((control i x).snoc (head r0 .nil)).columns = x.columns ++ [r,head r0 .nil] := by rw [Expr.columns,control,Expr.columns,List.append_assoc];rfl
    dsimp only [f,head] at y ⊢
    rw [y,Nat.sub_zero,show r0-1=x.columns.length from rfl,List.getElem?_append_right le_rfl,List.drop_append,
      List.drop_eq_nil_of_le (by omega),show r0-x.columns.length=1 by omega]
    simp [a,r,head,Column.entries,retain,Expr.ofColumns,single,r0]
  have u : (row i x (m+1)).columns = (control i x).columns ++ List.replicate m r := by
    clear y
    induction m with
    | zero => rw [List.replicate_zero,List.append_nil];rfl
    | succ m ih => rw [row,control,Expr.columns,ih,List.append_assoc,List.replicate_succ']
  rw [y,q,Option.some.injEq]
  apply cols_inj
  rw [roof,mark,replace,fixed0,TBMSY.Band.list_columns,u]

theorem row_props (p : Solid b) (m : ℕ) : Solid (row i b m) ∧ (row i b m).columns.length = m+b.columns.length ∧
    b.columns <+: (row i b m).columns := by
  induction m with
  | zero => exact ⟨p,by rw [row,zero_add],List.prefix_refl _⟩
  | succ m ih =>
    rw [row,control,Expr.columns,List.length_append,List.length_singleton,ih.2.1]
    refine ⟨?_,by omega,ih.2.2.trans (List.prefix_append ..)⟩
    obtain ⟨h,e,p⟩ := ih.1
    refine ⟨control i h,by rw [e,control,Expr.append_snoc],?_⟩
    intro c l;rcases List.mem_append.mp l with l|l
    · exact p c l
    obtain rfl := List.mem_singleton.mp l;simp

theorem read_marker (s : Mask n (i+1) b) (g : Generated (mark (slot (i+1)) b)) :
    Path (roof i b) (mark (slot (i+1)) b) := by
  obtain ⟨a,m,_,_,l,⟨z,p⟩⟩ := s
  let r := slot (i+1)
  let c := (head (slot i) .nil).snoc 1 .nil
  let y := Expr.ofColumns z
  let u := (single (pile r (m+1))).append y
  have e : a.columns.length+1 = r := by unfold r;unfold slot at *;omega
  have h : b = (a.snoc c).append u := by
    apply cols_inj
    rw [← p,Expr.columns_append,show u = _ from rfl,Expr.columns_append,show y = _ from rfl,TBMSY.Band.list_columns,
      pad,Expr.columns,List.append_assoc];rfl
  have t := splice_one (c:=c) (d:=.nil) a u e c.entries (by simp [c,head,Column.entries,retain])
  dsimp only at t
  rw [←h,show Column.ofEntries _ = c by simp [Column.entries,c,head,raise,Column.ofEntries]] at t
  have z0 : r+(u.columns.length+1) = b.columns.length+1 := by
    have z1 := congrArg (fun t : Expr => t.columns.length) h
    simp only [Expr.columns_append,List.length_append,Expr.columns,List.length_singleton] at z1
    omega
  have h0 : raise r (u.columns.length+1) u = (single (pile (b.columns.length+1) (m+1))).append
      (raise r (u.columns.length+1) y) := by
    apply cols_inj
    generalize eq : u.columns.length+1 = d at z0 ⊢
    rw [raised_columns,show u=_ from rfl,Expr.columns_append,List.map_append,←raised_columns,Expr.columns_append,
      raised_columns y,single,raise,raise,shift_pile,z0];rfl
  rw [h0] at t
  have k := hit g t
  have q : Path ((control i b).snoc (pile (b.columns.length+1) (m+1))) (mark r b) := by
    apply Relation.ReflTransGen.tail _ (show Raw.Step _ (mark r b) from ⟨by simp [mark],1,t⟩)
    apply R4Prefix.columns k
    rw [Expr.columns_append,Expr.columns_append,←List.append_assoc];exact List.prefix_append ..
  exact (clip_pile (r:=1) (by omega) (by decide) (generated g q)).trans q

theorem earlier (s : Mask n (i+1) b) : Mask n i b ∧ slot (i+1)+1 ≤ b.columns.length := by
  obtain ⟨a,m,s,_,l,p⟩ := s
  exact ⟨extend_mask s (((List.prefix_append ..).trans (List.prefix_append ..)).trans p),
    (pad_len _ l).symm.le.trans p.length_le⟩

#print axioms read_marker
end R5Pos.Zeta
