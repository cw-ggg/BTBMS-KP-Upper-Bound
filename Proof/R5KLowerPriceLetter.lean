import R5KLowerPriceRoot

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5KLowerPrice
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second LetterHeight
open R4Lower R4Prefix
variable {f g : Frame} {u v z r : Nat} {s : Column} {x y src : Expr}

def nest (f g : Frame) (x : Expr) := f.put (g.put x)

theorem loc (b : Rows g (u+1) v) (hs : Shell v s) :
    locate (u+1) (g.put (ctrl s z)) = some (markAt 1 z (v+2) s) := by
  simp [Frame.put,ctrl,letter,locate,b.len,hs.ne,Expr.columns,above,markAt]

theorem dispatch (a : Donors f u) (b : Rows g (u+1) v) (hs : Shell v s) (hi : z ≤ u) :
    Raw.fs (nest f g (ctrl s z)) 2 = splice 0 (nest f g (ctrl s z)) (markAt 2 z (v+2) s) 2 := by
  rw [nest,Raw.fs,Frame.put,run,Nat.zero_add,a.len,loc b hs]
  simp [markAt,above,hi]

theorem decrement (a : Donors f u) (b : Rows g (u+1) v) (hs : Shell v s)
    (pos : 0 < z) (hi : z ≤ v) :
    ∃ cs, Raw.fs (nest f g (ctrl s z)) 2 = some (nest f g (Expr.ofColumns cs)) ∧
      Result s z (v+2) cs := by
  have len := b.len
  rcases le_or_gt z u with h|h
  · obtain ⟨cs,e,hc⟩ := restore (outer a) (Nat.zero_le _) pos h (by omega) hs
      (begins b (starts_ctrl (z:=z) hs)) (live_outer b hs)
    rw [dispatch a b hs h,nest,e]
    exact ⟨cs,by simp [nest,Frame.put,ctrl,letter,replace,fixed0,fixedCol,bump,Expr.columns],hc⟩
  obtain ⟨cs,e,hc⟩ := restore b h pos hi (by omega) hs (starts_ctrl (z:=z) hs) (live_inner hs)
  have rin : run (u+1) (g.put (ctrl s z)) 2 = some (g.put (Expr.ofColumns cs)) := by
    rw [Frame.put,run,b.len,show locate (v+1) (ctrl s z) = some (markAt 0 z (v+2) s) by
      simp [locate,ctrl,letter,markAt,hs.ne,Expr.columns]]
    simp only [markAt,Bool.false_eq_true,false_and,false_or,if_false,if_neg (by omega : ¬ v+1 < z+1)]
    change splice _ (g.put _) (markAt 1 z (v+2) s) _ = _
    rw [e]; simp [Frame.put,ctrl,letter,replace,fixed0,fixedCol,bump,Expr.columns]
  refine ⟨cs,?_,hc⟩
  rw [nest,Raw.fs,Frame.put,run,Nat.zero_add,a.len,loc b hs]
  simp only [markAt,Bool.false_eq_true,false_and,false_or,if_false,if_pos (by omega : u+1 < z+1),rin]
  rfl

theorem replace_head {c : Column} {p w : Nat} {B : Expr}
    (hx : Starts (B.snoc (c.snoc p x)) w) (k n : Nat) (fresh : List Column) :
    Starts (replace k n fresh 2 (B.snoc (c.snoc p x))) (bump k n w) := by
  obtain ⟨a,as,h,es,eq,e⟩ := hx
  rw [Expr.columns] at eq
  rw [Starts,replace,Expr.columns,raised_columns]
  cases he : B.columns with
  | cons d ds =>
    rw [he,List.cons_append,List.cons.injEq] at eq
    rw [eq.1,List.map_cons,List.cons_append]
    refine ⟨_,_,raise k n h,es.map (raised k n),rfl,?_⟩
    rw [raised_entries,e,List.map_cons]; rfl
  | nil =>
    rw [he,List.nil_append,List.cons.injEq] at eq
    rw [← eq.1,Column.entries] at e
    rw [List.map_nil,List.nil_append]
    cases ec : c.entries with
    | nil =>
      rw [ec,List.nil_append,List.cons.injEq,Prod.mk.injEq] at e
      refine ⟨_,[],replace k n fresh 1 x,[],rfl,?_⟩
      rw [Column.entries,raised_entries,ec,e.1.1]; rfl
    | cons v vs =>
      rw [ec,List.cons_append,List.cons.injEq] at e
      refine ⟨_,[],raise k n h,vs.map (raised k n) ++ [(bump k n p,replace k n fresh 1 x)],rfl,?_⟩
      rw [Column.entries,raised_entries,ec,e.1]; rfl

theorem zero (a : Donors f u) (b : Rows g (u+1) v) (hs : Shell v s) :
    ∃ w, Raw.fs (nest f g (ctrl s 0)) 2 = some (nest f g (Expr.ofColumns (s :: w.columns))) ∧
      Starts w (v+2) := by
  let h := g.put (ctrl s 0)
  let after := (Expr.ofColumns (f.b.columns.drop 1)).snoc (f.P.snoc f.p h)
  let fresh := loop (markAt 2 0 (v+2) s) after [] 1 1
  have hw := replace_head (next_starts a h) 1 (v+2-1) fresh
  rw [bump,if_neg (lt_irrefl _),Nat.add_sub_of_le (by omega)] at hw
  have ix : (f.put h).columns[0]? = some Column.nil := by
    rw [Frame.put,Expr.columns,List.getElem?_append_left (by rw [a.len]; exact a.pos),a.zero]
  have yl : (f.put h).columns.length = u+1 := by simp [Frame.put,Expr.columns,a.len]
  refine ⟨_,?_,hw⟩
  rw [dispatch a b hs (Nat.zero_le _)]
  change splice 0 (f.put h) (markAt 2 0 (v+2) s) 2 = _
  unfold splice
  rw [if_neg (by simp [markAt,yl])]
  simp only [markAt,Nat.sub_zero,Nat.add_sub_cancel,ix,Option.getD_some,outer_after a.len a.pos,
    reduceCtorEq,false_and,and_false,if_false,Column.entries,retain]
  rw [loop]
  simp only [prepend,reduceCtorEq,if_false,Nat.zero_mul,Nat.zero_add,Nat.one_mul,
    ← raised_entries,fixedCol,List.map_nil,List.append_nil,listed]
  simp only [nest,h,Frame.put,ctrl,letter,replace,fixed0,fixedCol,bump,Nat.add_zero,ite_self,
    Expr.columns,List.nil_append]
  rfl

theorem copy_one (a : Donors f u) (b : Rows g (u+1) v) (hs : Shell v s) :
    Raw.fs (nest f g ((letter s).snoc (bare (v+2)))) 1 =
      some (nest f g ((letter s).snoc s)) := by
  let h := (letter s).snoc (bare (v+2))
  let m : Focus := ⟨v+2,v+3,.nil,0,false⟩
  have l : locate (v+1) h = some m := by simp [m,h,letter,locate,bare,Expr.columns]
  have runh : run (v+1) h 1 = some ((letter s).snoc s) := by
    have high : s.entries.map (fun e => (e.1,raise (v+2) (v+3-(v+2)) e.2)) = s.entries := by
      apply List.map_congr_left (g:=id) _ |>.trans (List.map_id _)
      intro e he
      exact Prod.ext rfl (by change raise _ _ e.2 = e.2; rw [hs.2 e he,raise])
    have ret : retain (v+2) (v+3-(v+2)) s.entries [] = s.entries := by
      cases s.entries <;> rw [retain]
    unfold h
    rw [bare,run,locate,show v+1+(letter s).columns.length+1 = v+3 from rfl]
    change splice _ h m 1 = _
    unfold splice
    rw [if_neg (by simp [h,m,letter,Expr.columns])]
    have ix : h.columns[0]? = some s := rfl
    have aft : Expr.ofColumns (h.columns.drop 1) = .snoc .nil (bare (v+2)) := rfl
    simp only [m,show v+2-(v+1)=1 by omega,Nat.sub_self,ix,Option.getD_some,Column.entries,ret,aft,reduceCtorEq,
      false_and,and_false,if_false,loop,prepend,List.map_nil,List.nil_append,Nat.zero_add,Nat.one_mul,high,listed]
    change some (replace 0 0 [s] 0 h) = _
    rw [show h = (letter s).snoc _ from rfl,replace,fixed0]
    exact congrArg some (Trim.recover ((letter s).snoc s))
  have len := b.len
  have e : locate (u+1) (g.put h) = some (above m) := by rw [Frame.put,locate,len,l]
  change Raw.fs (f.put (g.put h)) 1 = _
  rw [Raw.fs,Frame.put,run,Nat.zero_add,a.len,e]
  have hgt : u+1 < v+2 := by omega
  simp only [above,m,Bool.false_eq_true,false_and,false_or,hgt,if_true,if_false]
  rw [Frame.put,run,len,l]
  simp only [m,Bool.false_eq_true,false_and,false_or,if_false,if_pos (by omega : v+1 < v+2),runh]
  rfl

def On (f g : Frame) (src x : Expr) := Path (nest f g x) src

theorem On.clip (h : On f g src x) (gen : Generated src) (p : Fragment y x) : On f g src y :=
  (Archive.atom (generated gen h) (.inside (.inside (fragment p)))).trans h

theorem On.step (h : On f g src x) {n : Nat}
    (e : Raw.fs (nest f g x) n = some (nest f g y)) : On f g src y :=
  Relation.ReflTransGen.head ⟨by simp [nest,Frame.put],n,e⟩ h

theorem down (a : Donors f u) (b : Rows g (u+1) v) (hs : Shell v s)
    (gen : Generated src) (p : On f g src (ctrl s z)) (hi : z ≤ v) (le : r ≤ z) :
    On f g src (ctrl s r) := by
  induction z with
  | zero => exact (Nat.eq_zero_of_le_zero le).symm ▸ p
  | succ z ih =>
    rcases le.eq_or_lt with rfl|lt
    · exact p
    obtain ⟨cs,e,c,rest,h,es,eq,ec,_⟩ := decrement a b hs (Nat.succ_pos z) hi
    exact ih ((p.step e).clip gen (.slot (b:=.nil) (by rw [TBMSY.Band.list_columns,eq]; rfl)
      ec (.empty _))) (by omega) (by omega)

theorem finish (a : Donors f u) (b : Rows g (u+1) v) (hs : Shell v s)
    (gen : Generated src) (p : On f g src (ctrl s z)) (hi : z ≤ v) :
    On f g src ((letter s).snoc (bare (v+1))) := by
  have low := down a b hs gen p hi (Nat.zero_le z)
  obtain ⟨w,fs,c,cs,h,es,e,ec⟩ := zero a b hs
  have clip : On f g src ((letter s).snoc (bare (v+2))) :=
    (low.step fs).clip gen (.slot (P:=.nil) (cs:=cs) (by rw [TBMSY.Band.list_columns,e]; rfl)
      ec (.empty _))
  obtain ⟨l,el⟩ := hs.1
  exact (clip.step (copy_one a b hs)).clip gen (.slot (P:=.nil) (cs:=[]) rfl el (.empty _))

theorem write_label (a : Donors f u) (b : Rows g (u+1) v)
    (gen : Generated src) (p : On f g src (ctrl (bare (v+1)) z)) (hi : z ≤ v) (lt : r < z) :
    On f g src ((letter (two (v+1) (r+1))).snoc (bare (v+1))) := by
  have low := down a b (Shell.one _) gen p hi (show r+1 ≤ z from lt)
  obtain ⟨cs,e,c,rest,h,es,eq,ec,hh⟩ := decrement a b (Shell.one _) (Nat.succ_pos r) (by omega)
  have clip := (low.step e).clip gen (.slot (b:=.nil) (by rw [TBMSY.Band.list_columns,eq]; rfl) ec hh.cut)
  apply finish a b (Shell.pair _ _) gen (z:=r) _ (by omega)
  apply clip.step (n:=2)
  rw [Raw.fs,nest,Frame.put,run,Nat.zero_add,a.len]
  simp [nest,Frame.put,b.len,locate,run,above,bare,dropLast,TBMS.Floor.refine,ctrl,letter,two,Expr.columns]

def spare (g : Frame) (h : Expr) := g.b.snoc ((g.P.snoc g.p h).snoc g.p .nil)

theorem split (a : Donors f u) (b : Rows g (u+1) v)
    (gen : Generated src) (p : On f g src (x.snoc (bare (v+1)))) :
    Path (f.put (spare g x)) src := by
  let i := if g.P = .nil then 1 else 2
  let y := g.b.snoc ((g.P.snoc g.p x).snoc g.p x)
  have e : Raw.fs (nest f g (x.snoc (bare (v+1)))) i = some (f.put y) := by
    rw [Raw.fs,nest,Frame.put,run,Nat.zero_add,a.len]
    by_cases hp : g.P = .nil <;>
      simp [Frame.put,b.len,locate,run,above,bare,dropLast,TBMS.Floor.refine,hp,y,i]
  have dup : Path (f.put y) src := Relation.ReflTransGen.head ⟨by simp [nest,Frame.put],i,e⟩ p
  exact (Archive.atom (generated gen dup)
    (.inside (.inside (.columns (y:=.nil) List.nil_prefix)))).trans dup

end R5KLowerPrice
