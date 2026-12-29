import R5KLowerRestartCut

/- Outer construction adapted from ../collapse to literal dynamic keys. -/
/-! Finite stages of the positive graph. Prices are indexed by semantic
positions here, and by actual column numbers after placement. -/
set_option autoImplicit false
namespace R5KLowerRestart
open BTBMS QB QB.History QB.History.Phys Price

structure Stage where
  width : ℕ
  reg : ℕ → ℕ → Price → Prop
  valid : ∀ {a b q}, reg a b q → a < b ∧ b < width ∧ FitsAt (a+1) q

def Paid (G : Stage) (a b : ℕ) (q : Price) :=
  FitsAt (a+1) q ∧ ∃ p, G.reg a b p ∧ q ≤ p ∧ mark < q

structure Turn (G H : Stage) where
  c : ℕ
  u : ℕ
  β : Price
  above : mark < β
  control : Paid G c u β
  requests : Line
  legal : ∀ e ∈ requests, Paid G e.1 u e.2 ∧ e.2 < β
  width : H.width = G.width + (u-c)
  source : ∀ {a b q}, H.reg a b q →
    (∃ i k p, G.reg i k p ∧ a = shift c (u-c) i ∧ b = shift c (u-c) k ∧
      q ≤ lift c (u-c) p) ∨
    (∃ p, G.reg a b p ∧ b < u ∧ q ≤ p) ∨
    (∃ p, (a,p) ∈ requests ∧ b = u ∧ q ≤ p)

variable {G H : Stage} {a b c j i n t x u : ℕ} {T U : Tape} {p q : Price}

theorem Paid.bounds (h : Paid G a b q) : a < b ∧ b < G.width := by
  obtain ⟨_,_,e,_⟩ := h
  exact ⟨(G.valid e).1,(G.valid e).2.1⟩

abbrev Site := ℕ ↪o ℕ

def tag (z : Site) := move z z.strictMono

variable {z w : Site}

theorem tag_lt (z : Site) : StrictMono (tag z) := move_strict z.strictMono

theorem tag_fits (f : FitsAt (a+1) p) (l : z a < j) : FitsAt j (tag z p) := by
  exact Certificate.move f z.strictMono fun _ u =>
    (z.monotone (Nat.le_of_lt_succ u)).trans_lt l

theorem tag_const (z : Site) (f : FitsAt 0 p) : tag z p = p := by
  apply Price.ext
  exact ((Certificate.scope f).eq (f := z) (g := id) (fun _ h => (Nat.not_lt_zero _ h).elim)).trans (unit _)

theorem tag_top (z : Site) : tag z Price.top = Price.top := tag_const z (top_fits 0)
theorem tag_mark (z : Site) : tag z mark = mark := tag_const z (mark_fits 0)

theorem tag_same (f : FitsAt (a+1) p) (l : ∀ i, i ≤ a → w i = z i) : tag w p = tag z p :=
  Price.ext ((Certificate.scope f).eq fun _ h => l _ (Nat.le_of_lt_succ h))

structure Board (T : Tape) (G : Stage) (z : Site) (t x : ℕ) : Prop where
  early : ∀ a, a < G.width → z a < t
  path : ∀ {a b q}, G.reg a b q → Link T (tag z q) (z b) (z a)
  all : ∀ {a b}, a < b → b < G.width → Link T mark (z b) (z a)
  weak : ∀ a, a < G.width → Link T help t (z a)
  strong : ∀ a, a < G.width → a ≤ x → Link T mark t (z a)

theorem Board.paid (r : Board T G z t x) (h : Paid G a b q) : Link T (tag z q) (z b) (z a) := by
  obtain ⟨_,_,e,l,_⟩ := h
  exact (r.path e).weaken ((tag_lt z).monotone l)

theorem Board.left (r : Board T G z t x) (l : Left T U j) (v : t < j) : Board U G z t x :=
  ⟨r.early,fun e => l.link (r.path e) ((r.early _ (G.valid e).2.1).trans v),
    fun e h => l.link (r.all e h) ((r.early _ h).trans v),
    fun a h => l.link (r.weak a h) v,fun a h m => l.link (r.strong a h m) v⟩

namespace Turn
variable (r : Turn G H)

theorem lt : r.c < r.u := r.control.bounds.1
theorem bound : r.u < G.width := r.control.bounds.2

def old := shift r.c (r.u-r.c)

theorem old_lt : StrictMono r.old := fun _ _ => shift_strict _ _ _ _

theorem at_cut : r.old r.c = r.u := by have := r.lt; simp [old,shift]; omega

theorem range {a : ℕ} (h : a < G.width) : r.old a < H.width := by
  rw [r.width]; unfold old shift; split <;> omega

theorem cases_pos {a : ℕ} (h : a < H.width) : a < r.u ∨
    ∃ b, r.c ≤ b ∧ b < G.width ∧ a = r.old b := by
  by_cases t : a < r.u
  · exact .inl t
  rw [r.width] at h
  have := r.lt
  refine .inr ⟨a-(r.u-r.c),by omega,by omega,?_⟩
  unfold old shift; split <;> omega

theorem below (h : a < r.u) : a < G.width := h.trans r.bound

theorem pay (d : Board T G z t x) (lt : t < j) :
    ∃ q, FitsAt j q ∧ q < tag z r.β ∧ mark ≤ q ∧ ∀ e ∈ r.requests, tag z e.2 ≤ q := by
  let A : Line := r.requests.map fun e => (z e.1,tag z e.2)
  have h : ∀ e ∈ A, FitsAt j e.2 ∧ e.2 < tag z r.β := by
    intro e he
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp he
    have a := r.legal w hw
    exact ⟨tag_fits a.1.1 ((d.early _ (r.below a.1.bounds.1)).trans lt),(tag_lt z) a.2⟩
  have l : mark < tag z r.β := by
    have o := (tag_lt z) r.above
    rw [tag_mark] at o; exact o
  obtain ⟨q,a,b,c,u⟩ := budget A (fun e he => (h e he).1) (fun e he => (h e he).2)
    (mark_fits j) l
  exact ⟨q,a,b,c,fun e he => u (z e.1,tag z e.2) (List.mem_map.mpr ⟨e,he,rfl⟩)⟩

end Turn
end R5KLowerRestart
/-! The physical gap and the semantic gap generally have different lengths. -/
set_option autoImplicit false
namespace R5KLowerRestart.Turn
open QB QB.History QB.History.Phys Price
variable {G H : Stage} {z w : Site} {j a i : ℕ} {p : Price} (r : Turn G H)

def right (z : Site) (j : ℕ) := shift (z r.c) (j-z r.c)

theorem increasing (z : Site) (j : ℕ) : StrictMono (r.right z j) :=
  fun _ _ => shift_strict _ _ _ _

theorem start (l : z r.c < j) : r.right z j (z r.c) = j := by
  simp [right,shift]; omega

structure Places (z w : Site) (j : ℕ) : Prop where
  keep : ∀ i, i < r.u → w i = z i
  send : ∀ i, w (r.old i) = r.right z j (z i)

theorem place (l : z r.u < j) : ∃ w, r.Places z w j := by
  have e := r.lt
  have f := z.strictMono e
  let g (i : ℕ) := if i < r.u then z i else r.right z j (z (i-(r.u-r.c)))
  have m : StrictMono g := by
    intro a b h
    dsimp [g]; split
    · rename_i ha
      split
      · exact z.strictMono h
      · rename_i hb
        have v := (r.increasing z j).monotone
          (z.monotone (show r.c ≤ b-(r.u-r.c) by omega))
        rw [r.start (f.trans l)] at v
        exact ((z.strictMono ha).trans l).trans_le v
    · split
      · omega
      · exact r.increasing z j (z.strictMono (show a-(r.u-r.c) < b-(r.u-r.c) by omega))
  refine ⟨⟨⟨g,m.injective⟩,m.le_iff_le⟩,fun i hi => if_pos hi,?_⟩
  intro i
  change g (r.old i) = _
  by_cases k : i < r.c
  · simp [g,old,shift,k.trans e,not_le.mpr k,right,not_le.mpr (z.strictMono k)]
  · have u : i+(r.u-r.c) ≥ r.u := by omega
    simp [g,old,shift,le_of_not_gt k,not_lt.mpr u,right]

variable {r}

theorem Places.edge (m : r.Places z w j) (l : z r.c < j) : w r.u = j := by
  rw [← r.at_cut,m.send,r.start l]

theorem Places.before (m : r.Places z w j) (h : FitsAt (a+1) p) (l : a < r.u) :
    tag w p = tag z p := tag_same h (fun i u => m.keep i (u.trans_lt l))

theorem Places.after (m : r.Places z w j) (p : Price) :
    tag w (lift r.c (r.u-r.c) p) = lift (z r.c) (j-z r.c) (tag z p) := by
  apply Price.ext
  change rename w (rename r.old p.key) = rename (r.right z j) (rename z p.key)
  rw [twice,twice, show w ∘ r.old = r.right z j ∘ z from funext m.send]

end R5KLowerRestart.Turn
/-! One arbitrary graph step, using one helper. -/
set_option autoImplicit false
namespace R5KLowerRestart.Turn
open BTBMS QB QB.History QB.History.Phys Price
variable {G H : Stage} {T U : Tape} {z w : Site} {j a b t x n : ℕ} {p q : Price} {r : Turn G H}

structure Copy (r : Turn G H) (T U : Tape) (z w : Site) (t x j : ℕ) : Prop where
  board : Board T G z t x
  last : t < j
  places : r.Places z w j
  image : Image T U j (z r.c) (j-z r.c)
  leftMark : ∀ i, i < r.u → Link U mark j (z i)
  selected : ∀ e ∈ r.requests, Link U (tag z e.2) j (z e.1)

namespace Copy
variable (d : Copy r T U z w t x j)
include d

theorem base : z r.c < j := (d.board.early _ (r.below r.lt)).trans d.last

theorem path (h : H.reg a b p) : Link U (tag w p) (w b) (w a) := by
  rcases r.source h with ⟨i,k,u,e,rfl,rfl,l⟩|⟨u,e,t,l⟩|⟨u,e,rfl,l⟩
  · apply Link.weaken _ ((tag_lt w).monotone l)
    change Link U _ (w (r.old k)) (w (r.old i))
    rw [d.places.after,d.places.send,d.places.send]
    exact d.image.send ((d.board.early _ (G.valid e).2.1).trans d.last) (d.board.path e)
  · apply Link.weaken _ ((tag_lt w).monotone l)
    have s := (G.valid e).1.trans t
    rw [d.places.before (G.valid e).2.2 s,d.places.keep _ s,d.places.keep _ t]
    exact d.image.left.link (d.board.path e) ((d.board.early _ (r.below t)).trans d.last)
  · apply Link.weaken _ ((tag_lt w).monotone l)
    have m : Paid G a r.u u := (r.legal _ e).1
    rw [d.places.before m.1 m.bounds.1,d.places.edge d.base,d.places.keep _ m.bounds.1]
    exact d.selected _ e

theorem send (l : a < j) (h : Link T p a b) (f : FitsAt (z r.c) p) :
    Link U p (r.right z j a) (r.right z j b) := by
  have e := d.image.send l h
  rw [lift_fixed f] at e; exact e

theorem all (l : a < b) (v : b < H.width) : Link U mark (w b) (w a) := by
  rcases r.cases_pos v with k|⟨i,m,u,rfl⟩
  · rw [d.places.keep _ k,d.places.keep _ (l.trans k)]
    exact d.image.left.link (d.board.all l (r.below k)) ((d.board.early _ (r.below k)).trans d.last)
  rw [d.places.send]
  have hi := (d.board.early i u).trans d.last
  rcases r.cases_pos (l.trans v) with k|⟨o,_,_,rfl⟩
  · rw [d.places.keep _ k]
    rcases m.lt_or_eq with e|rfl
    · have z' := d.send hi (d.board.all e u) (mark_fits _)
      rw [r.start d.base] at z'
      exact z'.trans (d.leftMark _ k)
    · rw [r.start d.base]; exact d.leftMark _ k
  rw [d.places.send]
  exact d.send hi (d.board.all (r.old_lt.lt_iff_lt.mp l) u) (mark_fits _)

theorem weak (v : a < H.width) : Link U help (r.right z j t) (w a) := by
  rcases r.cases_pos v with k|⟨i,_,u,rfl⟩
  · have e := d.send d.last (d.board.weak _ (r.below r.lt)) (help_fits _)
    rw [r.start d.base] at e
    rw [d.places.keep _ k]
    exact e.trans ((d.leftMark _ k).weaken help_mark.le)
  rw [d.places.send]
  exact d.send d.last (d.board.weak _ u) (help_fits _)

theorem strong (v : a < H.width) (l : a ≤ r.old x) : Link U mark (r.right z j t) (w a) := by
  rcases r.cases_pos v with k|⟨i,_,u,rfl⟩
  · rw [d.places.keep _ k]
    by_cases m : r.c ≤ x
    · have e := d.send d.last (d.board.strong _ (r.below r.lt) m) (mark_fits _)
      rw [r.start d.base] at e
      exact e.trans (d.leftMark _ k)
    rw [old,shift,if_neg m] at l
    have e := d.send d.last (d.board.strong _ (r.below k) l) (mark_fits _)
    have z' := z.strictMono (lt_of_le_of_lt l (not_le.mp m))
    rw [show r.right z j (z a) = z a by simp [right,shift,z'.not_ge]] at e
    exact e
  rw [d.places.send]
  exact d.send d.last (d.board.strong _ u (r.old_lt.le_iff_le.mp l)) (mark_fits _)

theorem result : Board U H w (r.right z j t) (r.old x) :=
  ⟨fun _ h => (d.weak h).lt,fun e => d.path e,fun l e => d.all l e,
    fun _ e => d.weak e, fun _ e l => d.strong e l⟩
end Copy

theorem advance [Lower] (r : Turn G H) (std : IsStd (forest T (j+1))) (g : Good T (j+1))
    (d : Board T G z t x) (crew : Crew T t (n+1) j) :
    ∃ U w t' i, Board U H w t' (r.old x) ∧ Crew U t' n i ∧ Good U (i+1) ∧
      NonemptyReach (forest T (j+1)) (forest U (i+1)) := by
  obtain ⟨s,i,lt,h⟩ := crew.pop
  have jt := s.lt
  have ju := (d.early _ r.bound).trans jt
  have jc := (z.strictMono r.lt).trans ju
  obtain ⟨S,a⟩ := read std g (s.trans (d.weak _ r.bound))
  obtain ⟨q,b,l,y,v⟩ := r.pay d jt
  have st := a.path.reach.std std
  obtain ⟨U,u⟩ := expose st a.good (a.inherit (d.paid r.control)) b l (Nat.zero_lt_succ 0)
  obtain ⟨w,m⟩ := r.place ju
  have copy : r.Copy S U z w t x j :=
    ⟨d.left a.left jt,jt,m,u.image,fun _ k => u.saved y (a.inherit (d.all k r.bound)),
      fun e he => u.saved (v _ he) (a.inherit (d.paid (r.legal _ he).1))⟩
  have le : shift (z r.c) (j-z r.c) i + 1 ≤ j + 1*(j-z r.c) := by
    unfold shift; split <;> omega
  exact ⟨U,w,_,_,copy.result,(h.left a.left lt).send u.image lt,
    fun _ e => u.good _ (e.trans_le le),a.path.reach.then_pos
      (pos_trans u.path (trim le (u.path.reach.std st)))⟩

end R5KLowerRestart.Turn
/-! A change of mark is strict even after zero program steps. -/
set_option autoImplicit false
namespace R5KLowerRestart
open BTBMS QB QB.History QB.History.Phys Price
variable {G : Stage} {T U : Tape} {z : Site} {j a b t x y n : ℕ} {E : Forest}

def Ready (G : Stage) (x : ℕ) (E : Forest) : Prop := ∃ T z t j,
  E = forest T (j+1) ∧ Good T (j+1) ∧ Board T G z t x ∧ Link T mark j t

def Working (G : Stage) (x n : ℕ) (E : Forest) : Prop := ∃ T z t j,
  E = forest T (j+1) ∧ Good T (j+1) ∧ Board T G z t x ∧ Crew T t n j

theorem Ready.start [Lower] (h : Ready G x E) (std : IsStd E) (n : ℕ) :
    ∃ F, NonemptyReach E F ∧ Working G x (n+1) F := by
  obtain ⟨T,z,t,j,rfl,g,d,s⟩ := h
  obtain ⟨U,i,l,k,u,p⟩ := refill std g s n
  exact ⟨_,p,U,z,t,i,rfl,u,d.left l s.lt,k⟩

theorem Working.step [Lower] {H : Stage} (h : Working G x (n+1) E) (std : IsStd E) (r : Turn G H) :
    ∃ F, NonemptyReach E F ∧ Working H (r.old x) n F := by
  obtain ⟨T,z,t,j,rfl,g,d,s⟩ := h
  obtain ⟨U,w,v,i,e,c,u,p⟩ := r.advance std g d s
  exact ⟨_,p,U,w,v,i,rfl,u,e,c⟩

theorem Working.switch [Lower] (h : Working G x (n+1) E) (std : IsStd E) (u : x < G.width) (l : y < x) :
    ∃ F, NonemptyReach E F ∧ Ready G y F := by
  obtain ⟨T,z,t,j,rfl,g,d,crew⟩ := h
  have s := crew.pop.1
  have jt := s.lt
  have tx := d.early _ u
  obtain ⟨S,a⟩ := read std g s
  have st := a.path.reach.std std
  obtain ⟨U,v⟩ := expose st a.good (a.inherit (d.strong _ u le_rfl)) (help_fits j)
    help_mark (Nat.zero_lt_succ 0)
  have oldBoard := (d.left a.left jt).left v.left jt
  have next : Board U G z j y := by
    refine ⟨fun _ ha => (d.early _ ha).trans jt,fun e => oldBoard.path e,
      fun k e => oldBoard.all k e,fun i k => v.saved le_rfl (a.inherit (d.weak i k)),?_⟩
    intro i _ k
    exact v.inherit (a.left.link (d.all (k.trans_lt l) u) (tx.trans jt))
  have fresh := v.image.send jt (a.left.link (d.strong _ u le_rfl) jt)
  rw [lift_fixed (mark_fits _),show shift (z x) (j-z x) (z x) = j by simp [shift]; omega] at fresh
  have le : shift (z x) (j-z x) t + 1 ≤ j + 1*(j-z x) := by simp [shift,tx.le]; omega
  exact ⟨_,a.path.reach.then_pos (pos_trans v.path (trim le (v.path.reach.std st))),
    U,z,j,_,rfl,fun _ e => v.good _ (e.trans_le le),next,fresh⟩

theorem Ready.ne (h : Ready G x E) : E ≠ Tree.empty := by
  obtain ⟨_,_,_,_,rfl,_⟩ := h
  simp [forest_succ,Tree.empty]

end R5KLowerRestart
