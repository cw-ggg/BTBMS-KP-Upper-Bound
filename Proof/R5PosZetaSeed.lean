import R5PosZetaMove
/-! 反复生成控制列。每次消耗一个裸头。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
namespace R5Pos.Zeta
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep
open scoped Ordinal
variable {x b y h : Expr} {c : Column} {n v i k : ℕ}

noncomputable def pile (v : ℕ) : ℕ → Column
  | 0 => .nil
  | m+1 => (pile v m).snoc v .nil

theorem entries (v m : ℕ) : (pile v m).entries = List.replicate m (v,Expr.nil) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pile,Column.entries,ih,List.replicate_succ']

theorem shift_pile (v n m : ℕ) : raiseColumn v n (pile v m) = pile (v+n) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [pile,raiseColumn,raise,bump,ih]

theorem clip_pile {r m : ℕ} (l : r ≤ m) (p : 0 < r) (g : Generated (b.snoc (pile v m))) :
    Path (b.snoc (pile v r)) (b.snoc (pile v m)) := by
  apply Archive.atom g
  apply AtomPrefix.heads
  · cases r with
    | zero => omega
    | succ r => simp [pile]
  rw [entries,entries]
  exact ⟨List.replicate (m-r) _, by rw [←List.replicate_add,Nat.add_sub_of_le l]⟩

theorem splice_one {d c : Column} (b x : Expr) (l : b.columns.length+1 = v)
    (keep : List Entry) (u : retain v (x.columns.length+1) c.entries d.entries = keep) :
    let a := (b.snoc c).append x
    Raw.fs (a.snoc (d.snoc v .nil)) 1 = some ((a.snoc (Column.ofEntries (d.entries ++
        keep.map (fun t => (t.1,raise v (x.columns.length+1) t.2))))).append (raise v (x.columns.length+1) x)) := by
  let a := (b.snoc c).append x
  let t := x.snoc (d.snoc v .nil)
  have q : (a.snoc (d.snoc v .nil)).columns = b.columns ++ c :: t.columns := by
    rw [show a=_ from rfl,←Expr.append_snoc,Expr.columns_append,Expr.columns,List.append_assoc];rfl
  have z : a.columns.length = v + x.columns.length := by
    rw [show a=_ from rfl,Expr.columns_append,List.length_append,Expr.columns,List.length_append,List.length_singleton,l]
  dsimp only
  rw [Raw.fs,run,locate,Nat.zero_add,z]
  change splice 0 (a.snoc (d.snoc v .nil)) ⟨v,_,d,0,false⟩ 1 = _
  rw [splice,if_neg (by simp only [Expr.columns,List.length_append,List.length_singleton];omega)]
  dsimp only
  rw [q,Nat.sub_zero,show v-1=b.columns.length by omega,List.getElem?_append_right le_rfl,List.drop_append,
    List.drop_eq_nil_of_le (by omega),show v-b.columns.length=1 by omega,List.nil_append,List.drop_succ_cons,
    List.drop_zero,show Expr.ofColumns t.columns = t from cols_inj (TBMSY.Band.list_columns _),
    show v+x.columns.length+1-v=x.columns.length+1 by omega]
  simp only [Nat.sub_self,List.getElem?_cons_zero,Option.getD_some,u]
  rw [loop,prepend,if_neg (by simp [t]),Option.some.injEq]
  apply cols_inj
  simp only [a,t,show v+x.columns.length+1-v=x.columns.length+1 by omega,replace,fixed0,Nat.zero_mul,low_zero,Nat.zero_add,Nat.one_mul,loop,TBMSY.Band.list_columns,
    Expr.columns_append,Expr.columns,List.append_assoc,List.append_nil]
  rfl

noncomputable def pad (i : ℕ) (b : Expr) (m : ℕ) := (control i b).snoc (pile (slot (i+1)) m)

theorem pad_len (m : ℕ) (l : b.columns.length = slot i+1) : (pad i b m).columns.length = slot (i+1)+1 := by
  simp only [pad,control,Expr.columns,List.length_append,List.length_singleton,l,slot];omega

theorem pad_solid (i m : ℕ) (s : Solid b) : Solid (pad i b (m+1)) := by
  obtain ⟨a,e,u⟩ := s
  refine ⟨pad i a (m+1),by rw [pad,pad,control,control,e,Expr.append_snoc,Expr.append_snoc],?_⟩
  intro c t
  rcases List.mem_append.mp t with t|t
  · rcases List.mem_append.mp t with t|t
    · exact u _ t
    obtain rfl := List.mem_singleton.mp t;simp
  obtain rfl := List.mem_singleton.mp t;simp [pile]

theorem peel (m : ℕ) (l : b.columns.length = slot i+1) :
    Raw.fs (pad i b (m+3)) 2 = some ((pad i b (m+2)).snoc (pile (slot (i+1)+1) (m+2))) := by
  let r := slot (i+1)
  let d := pile r (m+2)
  let c := (head (slot i) .nil).snoc 1 .nil
  have e : b.columns.length+1 = r := by unfold r;unfold slot at *;omega
  have t : retain r 1 c.entries d.entries = [] := by
    rw [show d=pile r (m+2) from rfl,entries,List.replicate_succ,List.replicate_succ]
    simp [c,head,Column.entries,retain,TBMS.Native.cmp,expr_comparators,Expr.columns,raise,lexRun]
  change Raw.fs ((b.snoc c).snoc (d.snoc r .nil)) 2 = some (((b.snoc c).snoc d).snoc _)
  rw [Raw.fs,run,locate,Nat.zero_add,show (b.snoc c).columns.length = r by simp [Expr.columns,e]]
  change splice 0 _ ⟨r,r+1,d,0,false⟩ 2 = _
  rw [splice,if_neg (by simp only [Expr.columns,List.length_append,List.length_singleton];omega)]
  dsimp only
  rw [Expr.columns,Expr.columns,List.append_assoc,Nat.sub_zero,show r-1=b.columns.length by omega,
    List.getElem?_append_right le_rfl,List.drop_append,List.drop_eq_nil_of_le (by omega),
    show r-b.columns.length=1 by omega,List.nil_append,show r+1-r=1 by omega]
  have g (j : ℕ) : Column.ofEntries (d.entries.map (raised r j)) = pile (r+j) (m+2) := by
    rw [←raised_entries,show raiseColumn r j d = _ from shift_pile r j (m+2)]
    exact column_eq (entries_of_list _)
  simp [t,show Expr.ofColumns [d.snoc r .nil] = single (d.snoc r .nil) from rfl,loop,prepend,replace,single,show r+1-r=1 by omega,g,fixed0,TBMSY.Band.list_columns,Expr.columns]
  apply cols_inj;rw [TBMSY.Band.list_columns];simp [Expr.columns,raise,r,d]

theorem back (m : ℕ) (l : b.columns.length = slot i+1) :
    Raw.fs (mark (slot (i+1)+1) (pad i b m)) 1 = some ((pad i b m).snoc (pile (slot (i+1)) m)) := by
  let r := slot (i+1)
  let a := control i b
  let c := pile r m
  have e : a.columns.length+1 = r+1 := by simp only [a,control,Expr.columns,List.length_append,List.length_singleton,l,r,slot];omega
  have t := splice_one (c:=c) (d:=.nil) a .nil e c.entries (by
    rw [Column.entries];cases c.entries <;> rw [retain])
  dsimp only at t
  rw [Expr.append_nil,raise,Expr.append_nil,Column.entries,List.nil_append] at t
  have h : c.entries.map (fun t => (t.1,raise (r+1) (Expr.nil.columns.length+1) t.2)) = c.entries := by
    simp [c,entries,raise]
  rw [h,show Column.ofEntries c.entries=c from column_eq (entries_of_list _)] at t
  exact t

theorem advance (m : ℕ) (l : b.columns.length = slot i+1) :
    Raw.fs ((pad i b m).snoc (pile (slot (i+1)) 2)) 1 = some (pad (i+1) (pad i b m) m) := by
  let r := slot (i+1)
  let c := (head (slot i) .nil).snoc 1 .nil
  let x := single (pile r m)
  have e : b.columns.length+1 = r := by unfold r;unfold slot at *;omega
  have t := splice_one (c:=c) (d:=head r .nil) b x e [(1,.nil)] (by
    simp [c,head,Column.entries,retain,TBMS.Native.cmp,expr_comparators,Expr.columns,raise,lexRun])
  rw [show raise r (x.columns.length+1) x=single (pile (slot (i+2)) m) by
    change raise r 2 (.snoc .nil _) = _
    rw [raise,shift_pile,show r+2=slot (i+2) by unfold r slot;omega];rfl] at t
  exact t

theorem descend {m : ℕ} (l : b.columns.length = slot i+1) (g : Generated (pad i b (m+3))) :
    Path (pad (i+1) (pad i b (m+2)) (m+2)) (pad i b (m+3)) := by
  let p := pad i b (m+2)
  have a := peel m l
  have u : Path (mark (slot (i+1)+1) p) (pad i b (m+3)) :=
    (clip_pile (r:=1) (by omega) (by decide) (hit g a)).tail ⟨by simp [pad],2,a⟩
  have h := generated g u
  have e := back (m+2) l
  have t := (clip_pile (r:=2) (by omega) (by decide) (hit h e)).tail (show Raw.Step _ (mark (slot (i+1)+1) p) from ⟨by simp [mark],1,e⟩)
  exact (Relation.ReflTransGen.single (show Raw.Step _ (p.snoc (pile (slot (i+1)) 2)) from
    ⟨by simp,1,advance (m+2) l⟩)).trans (t.trans u)

noncomputable def Mask (n : ℕ) : ℕ → Expr → Prop
  | 0,b => (Iter.source n).columns <+: b.columns
  | i+1,b => ∃ a m, Mask n i a ∧ Solid a ∧ a.columns.length = slot i+1 ∧ (pad i a (m+1)).columns <+: b.columns

theorem extend_mask (s : Mask n i b) (u : b.columns <+: x.columns) : Mask n i x := by
  cases i with
  | zero => exact List.IsPrefix.trans s u
  | succ i =>
    obtain ⟨a,m,v,w,l,p⟩ := s
    exact ⟨a,m,v,w,l,p.trans u⟩

def base (n : ℕ) := (Iter.controller n).snoc (head 5 (stair 6 1))

theorem start (n m : ℕ) : Raw.fs (base n) m = some (pad 0 (Iter.source n) (m+1)) := by
  have e (j : ℕ) : TBMS.Floor.refine .nil 5 (List.replicate j .nil) = pile 5 j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [List.replicate_succ',TBMS.Floor.refine,List.foldl_append,pile,←ih];rfl
  change some ((Iter.controller n).snoc (TBMS.Floor.refine .nil 5 (List.replicate (m+1) .nil))) = _
  rw [e];rfl

theorem supply (n i m : ℕ) : ∃ b, Mask n i b ∧ Solid b ∧ b.columns.length = slot i+1 ∧
    Path (pad i b (m+2)) (base n) := by
  induction i generalizing m with
  | zero => exact ⟨Iter.source n,List.prefix_refl _,Iter.source_solid n,rfl,.single ⟨by simp [base],m+1,start n (m+1)⟩⟩
  | succ i ih =>
    obtain ⟨a,s,f,l,u⟩ := ih (m+1)
    exact ⟨pad i a (m+2),⟨a,m+1,s,f,l,List.prefix_refl _⟩,pad_solid _ _ f,pad_len _ l,
      (descend l (generated (Iter.raised_guard n) u)).trans u⟩

#print axioms supply
end R5Pos.Zeta
