import R5KPhysDonor

/-! Descend the control along positive donors, duplicate a restored parent
by the special rule, then turn a zero control into a same-layer query. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace QB.History.Phys.Splice
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second LetterHeight
open R4Lower
variable {f : R4Lower.Frame} {u z v p : Nat} {D src : Expr} {s : Column}

theorem descend (cap : Cap f src) (a : Donors f u) (hd : Starts D (u+1))
    (ns : s ≠ .nil) (hs : R4Prefix.Naked s) (hx : f.Reach src (focus D s z))
    (hu : z ≤ u) (hv : v ≤ z) : f.Reach src (focus D s v) := by
  induction z with
  | zero => exact (Nat.eq_zero_of_le_zero hv).symm ▸ hx
  | succ z ih =>
    rcases hv.eq_or_lt with rfl | lt
    · exact hx
    obtain ⟨y,fs,c,cs,h,es,e,ec,_⟩ := lower_focus a hd ns hs (Nat.succ_pos z) hu
    exact ih ((hx.next fs).cut cap (.slot e ec (.empty _))) (by omega) (by omega)

theorem duplicate (len : f.b.columns.length = u) (D : Expr) (p v : Nat) :
    Raw.fs (f.put (D.snoc ((bare p).snoc (v+1) (.snoc .nil (bare (atRow u D)))))) 2 =
    some (f.put (focus D (two p (v+1)) v)) := by
  rw [Raw.fs,R4Lower.Frame.put,run,Nat.zero_add,len]
  simp [locate,atRow,R4Lower.addr,run,above,bare,dropLast,TBMS.Floor.refine,
    R4Lower.Frame.put,focus,two]

theorem zero_control (cap : Cap f src) (a : Donors f u) (ns : s ≠ .nil)
    (hx : f.Reach src (focus D s 0)) :
    f.Reach src ((D.snoc s).snoc (bare (atRow u D))) := by
  let h := focus D s 0
  let after := (Expr.ofColumns (f.b.columns.drop 1)).snoc (f.P.snoc f.p h)
  have ix : (f.put h).columns[0]? = some Column.nil := by
    rw [R4Lower.Frame.put,Expr.columns,List.getElem?_append_left (by rw [a.len]; exact a.pos),a.zero]
  have ret : retain (0+1) (atRow u D-(0+1)) Column.nil.entries s.entries = [] := by
    rw [Column.entries,retain]
  have fs := splice_focus a.len ns a.pos.le ix ret (outer_after a.len a.pos h) (.inl (by simp)) 2
  let fresh := loop (mark u D.columns.length s 0) after [] 1 1
  have hw := replace_first (next_starts a h) 1 (atRow u D-1) fresh
  rw [bump,if_neg (lt_irrefl _),Nat.add_sub_of_le (by unfold atRow R4Lower.addr; omega)] at hw
  obtain ⟨c,cs,g,es,eq,ec⟩ := hw
  apply (hx.next fs).cut cap
  refine .slot (P:=.nil) (cs:=cs) ?_ ec (.empty _)
  rw [← eq,TBMSY.Band.list_columns,loop]
  simp only [prepend,mark,reduceCtorEq,if_false,Nat.zero_mul,Nat.zero_add,Nat.one_mul,
    ← raised_entries,fixedCol,Column.entries,List.map_nil,List.append_nil,listed,
    Expr.columns,List.append_assoc,List.singleton_append]
  rfl

theorem prepare_copy (cap : Cap f src) (a : Donors f u) (hd : Starts D (u+1))
    (hx : f.Reach src (focus D (bare p) z)) (hu : z ≤ u) (hv : v < z) :
    f.Reach src ((D.snoc (two p (v+1))).snoc (bare (atRow u D))) := by
  have ns : bare p ≠ .nil := by simp [bare]
  have hs : R4Prefix.Naked (bare p) := by simp [R4Prefix.Naked,bare,Column.entries]
  have first := descend cap a hd ns hs hx hu (show v+1 ≤ z from hv)
  obtain ⟨y,fs,c,cs,h,es,e,ec,hh⟩ := lower_focus a hd ns hs (Nat.succ_pos v) (by omega)
  have doubled := ((first.next fs).cut cap (.slot e ec hh.cut)).next (duplicate a.len D p v)
  apply zero_control cap a (by simp [two])
  exact descend cap a hd (by simp [two]) (by simp [R4Prefix.Naked,two,bare,Column.entries])
    doubled (by omega) (Nat.zero_le _)

#print axioms prepare_copy
end QB.History.Phys.Splice
