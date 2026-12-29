import R5KPhysTrim

/-! Raw pointers are one-based. Roots can occur in either frame. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5KLowerPrice
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second LetterHeight
open R4Lower

structure Rows (f : Frame) (k u : Nat) : Prop where
  len : k + f.b.columns.length = u
  early : ∀ i, k ≤ i → 0 < i → i < u → ∃ c, f.b.columns[i-k]? = some c ∧ First c i
  last : (f.P = .nil ∧ f.p = u) ∨ First f.P u

variable {f g : Frame} {u v k z t d : Nat} {s : Column} {x : Expr}

theorem outer (a : Donors f u) : Rows f 0 u := by
  exact ⟨by simp [a.len],fun i _ hi lt => a.early i hi lt,a.last⟩

def markAt (d z t : Nat) (s : Column) : Focus := ⟨z+1,t,s,d,false⟩

def Result (s : Column) (z t : Nat) (cs : List Column) : Prop :=
  ∃ c rest h es, cs = c :: rest ∧ c.entries = s.entries ++ (z,h) :: es ∧ Starts h t

def Live (d z t : Nat) (s : Column) (x : Expr) : Prop :=
  ∀ l : List Entry, Starts (replace (z+1) (t-(z+1))
    (prepend (markAt d z t s) .nil l 1 []) (d-1) x) t

theorem restore (a : Rows f k u) (lo : k ≤ z) (pos : 0 < z) (hi : z ≤ u)
    (lt : u+1 < t) (hs : Shell v s) (hx : Starts x (u+1)) (live : Live d u t s x) :
    ∃ cs, splice k (f.put x) (markAt d z t s) 2 = some (replace 0 0 cs d (f.put x)) ∧
      Result s z t cs := by
  have len : k + (f.put x).columns.length = u+1 := by
    simp [Frame.put,Expr.columns,← Nat.add_assoc,a.len]
  unfold splice
  rw [if_neg (by simp only [markAt]; omega)]
  simp only [markAt]
  rcases hi.eq_or_lt with rfl|lt'
  · have eq : z-k = f.b.columns.length := by have := a.len; omega
    let c := f.P.snoc f.p x
    have idx : (f.put x).columns[z+1-k-1]? = some c := by
      rw [show z+1-k-1 = f.b.columns.length by omega]; exact List.getElem?_concat_length
    have aft : Expr.ofColumns ((f.put x).columns.drop (z+1-k)) = .nil := by
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
    have hc : First c z := by
      rcases a.last with ⟨hp,h⟩|hp
      · exact ⟨x,[],by unfold c; rw [hp,h]; rfl,hx⟩
      exact hp.snoc _ _
    have nc : c.entries ≠ [] := by simp [c,Column.entries]
    simp only [idx,Option.getD_some,retain_all hs hc,aft,nc,and_false,if_false]
    refine ⟨_,rfl,?_⟩
    rw [loop,loop,loop]
    rcases a.last with ⟨hp,h⟩|hp
    · let fresh := prepend (markAt d z t s) .nil c.entries 1 []
      let y := replace (z+1) (t-(z+1)) fresh (d-1) x
      have ins : insertHigh (z+1) (t-(z+1)) d fresh c.entries = [(z,y)] := by
        unfold insertHigh
        rw [listed,show c = f.P.snoc f.p x from rfl,hp,h]; rfl
      change Result s z t (prepend (markAt d z t s) .nil c.entries 0 fresh)
      simp only [prepend,markAt,if_true,Nat.zero_mul,Nat.zero_add,Nat.one_mul,
        ← raised_entries,fixedCol,ins]
      exact ⟨_,[],y,[],rfl,entries _,live _⟩
    · obtain ⟨h,es,e,hh⟩ := hp
      simp only [prepend,if_true,Nat.zero_mul,Nat.zero_add,Nat.one_mul,← raised_entries,fixedCol,
        insertHigh,listed,show c = f.P.snoc f.p x from rfl,e,List.map_cons,List.cons_append]
      exact ⟨_,[],_,_,rfl,entries _,hh.lift lt.le⟩
  · obtain ⟨c,ix,hc⟩ := a.early _ lo pos lt'
    have hlen := a.len
    have idx : (f.put x).columns[z+1-k-1]? = some c := by
      rw [show z+1-k-1=z-k by omega,Frame.put,Expr.columns,List.getElem?_append_left (by omega),ix]
    have aft : Expr.ofColumns ((f.put x).columns.drop (z+1-k)) ≠ .nil := by
      rw [show z+1-k=z-k+1 by omega,outer_after rfl (show z-k < f.b.columns.length by omega)]
      simp
    simp only [idx,Option.getD_some,retain_all hs hc,aft,false_and,and_false,if_false]
    refine ⟨_,rfl,?_⟩
    obtain ⟨h,es,e,hh⟩ := hc
    rw [loop,prepend]
    simp only [if_neg aft,Nat.zero_mul,Nat.zero_add,Nat.one_mul,← raised_entries,fixedCol,e,List.map_cons]
    exact ⟨_,_,_,_,rfl,entries _,hh.lift (by omega)⟩

def letter (s : Column) : Expr := .snoc .nil s

def ctrl (s : Column) (z : Nat) := letter (s.snoc (z+1) .nil)

theorem live_inner (hs : Shell v s) : Live 1 v (v+2) s (ctrl s z) := by
  intro l
  exact second_starts hs 0 l

theorem starts_ctrl (hs : Shell v s) : Starts (ctrl s z) (v+1) := by
  obtain ⟨es,e⟩ := hs.1
  exact ⟨_,[],.nil,es ++ [(z+1,.nil)],rfl,by rw [Column.entries,e]; rfl⟩

theorem begins (a : Rows g (u+1) v) (hx : Starts x (v+1)) : Starts (g.put x) (u+1) := by
  have len := a.len
  rcases (show u+1 ≤ v by omega).eq_or_lt with eq|lt
  · have hz : g.b.columns = [] := List.length_eq_zero_iff.mp (by omega)
    have first : First (g.P.snoc g.p x) v := by
      rcases a.last with ⟨hp,h⟩|hp
      · exact ⟨x,[],by rw [hp,h]; rfl,hx⟩
      exact hp.snoc _ _
    obtain ⟨h,es,e,_⟩ := first
    exact ⟨g.P.snoc g.p x,[],h,es,by simp [Frame.put,Expr.columns,hz],by rw [eq]; exact e⟩
  obtain ⟨c,ix,h,es,e,_⟩ := a.early (u+1) le_rfl (by omega) lt
  rw [Nat.sub_self] at ix
  obtain ⟨l,he⟩ := List.getElem?_eq_some_iff.mp ix
  have hd := List.drop_eq_getElem_cons l
  rw [List.drop_zero,he] at hd
  exact ⟨_,_,h,es,by rw [Frame.put,Expr.columns,hd,List.cons_append],e⟩

theorem live_outer (a : Rows g (u+1) v) (hs : Shell v s) :
    Live 2 u (v+2) s (g.put (ctrl s z)) := by
  intro l
  have len := a.len
  have h := replace_first (begins a (starts_ctrl (z:=z) hs)) (u+1) (v+2-(u+1))
    (prepend (markAt 2 u (v+2) s) .nil l 1 [])
  rwa [bump,if_neg (lt_irrefl _),Nat.add_sub_of_le (by omega)] at h

end R5KLowerPrice
