import R5PosLimitMove
/-! 复制控制列时允许新列号远离旧列号。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace R5Pos.Limit
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep Zeta
open scoped Ordinal
open OrdinalBridge.TbmsLower (phi phi_normal phi_pos_eq lower)
variable {x a b y h : Expr} {c : Column} {n v i j k : ℕ} {w : GlobalWO} {θ : Ordinal.{0}}

noncomputable def grouped (i j : ℕ) (b : Expr) (m : ℕ) := (Zeta.control i b).snoc (pile (slot (j+1)) m)

theorem grouped_len (i m : ℕ) (l : b.columns.length = slot j+1) : (grouped i j b m).columns.length = slot (j+1)+1 := by
  simp only [grouped,Zeta.control,Expr.columns,List.length_append,List.length_singleton,l,slot];omega

theorem grouped_solid (i j m : ℕ) (s : Solid b) : Solid (grouped i j b (m+1)) := by
  obtain ⟨a,e,u⟩ := s
  refine ⟨grouped i j a (m+1),by rw [grouped,grouped,Zeta.control,Zeta.control,e,Expr.append_snoc,Expr.append_snoc],?_⟩
  intro c t
  rcases List.mem_append.mp t with t|t
  · rcases List.mem_append.mp t with t|t
    · exact u _ t
    obtain rfl := List.mem_singleton.mp t;simp
  obtain rfl := List.mem_singleton.mp t;simp [pile]

theorem peel (m : ℕ) (l : b.columns.length = slot j+1) :
    Raw.fs (grouped i j b (m+3)) 2 = some ((grouped i j b (m+2)).snoc (pile (slot (j+1)+1) (m+2))) := by
  let r := slot (j+1)
  let d := pile r (m+2)
  let c := (head (slot i) .nil).snoc 1 .nil
  have e : b.columns.length+1 = r := by unfold r;unfold slot at *;omega
  have t : retain r 1 c.entries d.entries = [] := by
    rw [show d=pile r (m+2) from rfl,Zeta.entries,List.replicate_succ,List.replicate_succ]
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

theorem back (m : ℕ) (l : b.columns.length = slot j+1) :
    Raw.fs (mark (slot (j+1)+1) (grouped i j b m)) 1 = some ((grouped i j b m).snoc (pile (slot (j+1)) m)) := by
  let r := slot (j+1)
  let a := Zeta.control i b
  let c := pile r m
  have e : a.columns.length+1 = r+1 := by simp only [a,Zeta.control,Expr.columns,List.length_append,List.length_singleton,l,r,slot];omega
  have t := splice_one (c:=c) (d:=.nil) a .nil e c.entries (by
    rw [Column.entries];cases c.entries <;> rw [retain])
  dsimp only at t
  rw [Expr.append_nil,raise,Expr.append_nil,Column.entries,List.nil_append] at t
  have h : c.entries.map (fun t => (t.1,raise (r+1) (Expr.nil.columns.length+1) t.2)) = c.entries := by
    simp [c,Zeta.entries,raise]
  rw [h,show Column.ofEntries c.entries=c from column_eq (entries_of_list _)] at t
  exact t

theorem advance (m : ℕ) (l : b.columns.length = slot j+1) :
    Raw.fs ((grouped i j b m).snoc (pile (slot (j+1)) 2)) 1 = some (Zeta.pad (j+1) (grouped i j b m) m) := by
  let r := slot (j+1)
  let c := (head (slot i) .nil).snoc 1 .nil
  let x := single (pile r m)
  have e : b.columns.length+1 = r := by unfold r;unfold slot at *;omega
  have t := splice_one (c:=c) (d:=head r .nil) b x e [(1,.nil)] (by
    simp [c,head,Column.entries,retain,TBMS.Native.cmp,expr_comparators,Expr.columns,raise,lexRun])
  rw [show raise r (x.columns.length+1) x=single (pile (slot (j+2)) m) by
    change raise r 2 (.snoc .nil _) = _
    rw [raise,shift_pile,show r+2=slot (j+2) by unfold r slot;omega];rfl] at t
  exact t

theorem descend {m : ℕ} (l : b.columns.length = slot j+1) (g : Generated (grouped i j b (m+3))) :
    Path (Zeta.pad (j+1) (grouped i j b (m+2)) (m+2)) (grouped i j b (m+3)) := by
  let p := grouped i j b (m+2)
  have a := peel (i:=i) m l
  have u : Path (mark (slot (j+1)+1) p) (grouped i j b (m+3)) :=
    (clip_pile (r:=1) (by omega) (by decide) (hit g a)).tail ⟨by simp [grouped],2,a⟩
  have h := generated g u
  have e := back (i:=i) (m+2) l
  have t := (clip_pile (r:=2) (by omega) (by decide) (hit h e)).tail (show Raw.Step _ (mark (slot (j+1)+1) p) from ⟨by simp [mark],1,e⟩)
  exact (Relation.ReflTransGen.single (show Raw.Step _ (p.snoc (pile (slot (j+1)) 2)) from
    ⟨by simp,1,advance (m+2) l⟩)).trans (t.trans u)

#print axioms descend
end R5Pos.Limit
