import R5KPhysTrim
import R4PrefixInner

/-! Generalize the splice computations of R4Lower and R4LowerZero to
an arbitrary inner prefix D starting at the dummy row. The first pointer
of the bare shell need not point to the owner. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace QB.History.Phys.Splice
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second LetterHeight
open R4Lower

variable {f : R4Lower.Frame} {u z v : Nat} {D : Expr} {s c : Column}

def focus (D : Expr) (s : Column) (z : Nat) := D.snoc (s.snoc (z+1) .nil)
def atRow (u : Nat) (D : Expr) := R4Lower.addr u D.columns.length

theorem retain_naked (hs : R4Prefix.Naked s) (hc : First c z) (k d : Nat) :
    retain k d c.entries s.entries = c.entries := by
  obtain ⟨h,es,e,hh⟩ := hc
  rw [e]
  generalize eq : s.entries = l
  have ok : ∀ a ∈ l, a.2 = Expr.nil := eq ▸ hs
  clear eq
  induction l with
  | nil => rw [retain]
  | cons a l ih =>
    rw [retain]
    simp only [ok a List.mem_cons_self, hh.first k d]
    exact ih (fun e he => ok e (List.mem_cons_of_mem _ he))

theorem splice_focus (len : f.b.columns.length = u) (ns : s ≠ .nil) (hz : z ≤ u)
    (idx : (f.put (focus D s z)).columns[z]? = some c)
    (ret : retain (z+1) (atRow u D-(z+1)) c.entries s.entries = c.entries)
    {a : Expr} (aft : Expr.ofColumns ((f.put (focus D s z)).columns.drop (z+1)) = a)
    (live : a ≠ .nil ∨ c.entries ≠ []) (n : Nat) :
    Raw.fs (f.put (focus D s z)) n = some (f.put (Expr.ofColumns
      (D.columns ++ loop (mark u D.columns.length s z) a c.entries 0 n))) := by
  let y := f.put (focus D s z)
  have loc : locate (u+1) (focus D s z) = some ⟨z+1,atRow u D,s,0,false⟩ := by
    simp [focus, locate, ns, atRow,R4Lower.addr]
  rw [Raw.fs, R4Lower.Frame.put, run, Nat.zero_add, len, loc]
  simp only [Bool.false_eq_true, false_and, false_or, if_false, if_neg (by omega : ¬u+1 < z+1)]
  change splice 0 y (mark u D.columns.length s z) n = _
  have yl : y.columns.length = u+1 := by simp [y, R4Lower.Frame.put, Expr.columns, len]
  unfold splice
  rw [if_neg (by simp only [mark, R4Lower.addr, yl]; omega)]
  simp only [show (mark u D.columns.length s z).root = z+1 from rfl, Nat.sub_zero, Nat.add_sub_cancel,
    show (mark u D.columns.length s z).below = s from rfl, show (mark u D.columns.length s z).tail = atRow u D from rfl]
  unfold y
  rw [idx, Option.getD_some, ret, aft, if_neg (by tauto)]
  simp only [R4Lower.Frame.put, focus, show (mark u D.columns.length s z).level = 1 from rfl, replace, fixed0,
    fixedCol, bump, Nat.add_zero, ite_self]

def Restores (u : Nat) (D : Expr) (s : Column) (z : Nat) (x : Expr) : Prop :=
  ∃ c cs h es, x.columns = D.columns ++ c :: cs ∧
    c.entries = s.entries ++ (z,h) :: es ∧ Starts h (atRow u D)

private theorem self_focus (a : Donors f u) (hd : Starts D (u+1)) (ns : s ≠ .nil)
    (hs : R4Prefix.Naked s) :
    ∃ y, Raw.fs (f.put (focus D s u)) 2 = some (f.put y) ∧ Restores u D s u y := by
  let h := focus D s u
  let c := f.P.snoc f.p h
  have idx : (f.put h).columns[u]? = some c := by
    rw [← a.len]; exact List.getElem?_concat_length
  have aft : Expr.ofColumns ((f.put h).columns.drop (u+1)) = .nil := by
    rw [List.drop_eq_nil_of_le (by simp [R4Lower.Frame.put,Expr.columns,a.len])]; rfl
  have hc : First c u := by
    rcases a.last with ⟨hp,eq⟩|hp
    · obtain ⟨b,bs,t,es,e,eb⟩ := hd
      refine ⟨h,[],by unfold c; rw [hp,eq]; rfl,?_⟩
      exact ⟨b,bs ++ [s.snoc (u+1) .nil],t,es,by unfold h; rw [focus,Expr.columns,e]; rfl,eb⟩
    · exact hp.snoc _ _
  have live : c.entries ≠ [] := by simp [c,Column.entries]
  refine ⟨_,splice_focus a.len ns le_rfl idx (retain_naked hs hc _ _) aft (.inr live) 2,?_⟩
  unfold Restores
  rw [TBMSY.Band.list_columns,loop]
  rcases a.last with ⟨hp,eq⟩|hp
  · let fresh := loop (mark u D.columns.length s u) .nil c.entries 1 1
    let g := Expr.ofColumns ((raise (u+1) (atRow u D-(u+1)) D).columns ++ fresh)
    have inc : u+1 ≤ atRow u D := by unfold atRow R4Lower.addr; omega
    obtain ⟨b,bs,t,es,e,eb⟩ := hd.lift inc
    have hg : Starts g (atRow u D) :=
      ⟨b,bs ++ fresh,t,es,by unfold g; rw [TBMSY.Band.list_columns,e]; rfl,eb⟩
    have ce : c.entries = [(u,h)] := by unfold c; rw [hp,eq]; rfl
    have ins : insertHigh (u+1) (atRow u D-(u+1)) 1 fresh c.entries = [(u,g)] := by
      rw [ce]; rfl
    have first : prepend (mark u D.columns.length s u) .nil c.entries 0 fresh =
        [Column.ofEntries (s.entries ++ [(u,g)])] := by
      unfold atRow at ins
      simp only [prepend,mark,if_true,Nat.zero_mul,Nat.zero_add,Nat.one_mul,
        ← raised_entries,fixedCol]
      rw [ins]
    rw [first]
    exact ⟨_,[],_,[],rfl,entries _,hg⟩
  · obtain ⟨g,es,e,hg⟩ := hp
    have hg' := hg.lift (d := atRow u D) (by unfold atRow R4Lower.addr; omega)
    simp only [prepend,mark,if_true,Nat.zero_mul,Nat.zero_add,Nat.one_mul,← raised_entries,fixedCol,
      insertHigh,listed,show c = f.P.snoc f.p h from rfl,e,List.map_cons,List.cons_append]
    exact ⟨_,[],_,_,rfl,entries _,hg'⟩

theorem lower_focus (a : Donors f u) (hd : Starts D (u+1)) (ns : s ≠ .nil)
    (hs : R4Prefix.Naked s) (hz : 0 < z) (hu : z ≤ u) :
    ∃ y, Raw.fs (f.put (focus D s z)) (if z = u then 2 else 1) = some (f.put y) ∧
      Restores u D s z y := by
  rcases hu.eq_or_lt with rfl|lt
  · rw [if_pos rfl]; exact self_focus a hd ns hs
  rw [if_neg lt.ne]
  obtain ⟨c,idx,hc⟩ := a.early z hz lt
  let h := focus D s z
  have ix : (f.put h).columns[z]? = some c := by
    rw [R4Lower.Frame.put,Expr.columns,List.getElem?_append_left (by rw [a.len]; exact lt),idx]
  refine ⟨_,splice_focus a.len ns lt.le ix (retain_naked hs hc _ _) (outer_after a.len lt h)
    (.inl (by simp)) 1,?_⟩
  obtain ⟨g,es,e,hg⟩ := hc
  have hg' := hg.lift (d := atRow u D) (by unfold atRow R4Lower.addr; omega)
  unfold Restores
  rw [TBMSY.Band.list_columns,loop]
  simp only [prepend,mark,reduceCtorEq,if_false,Nat.zero_mul,Nat.zero_add,Nat.one_mul,
    ← raised_entries,fixedCol,e,List.map_cons]
  exact ⟨_,_,_,_,rfl,entries _,hg'⟩

#print axioms lower_focus
end QB.History.Phys.Splice
