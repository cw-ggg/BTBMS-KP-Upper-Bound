import R5KCollapseSite

/-! One arbitrary graph step, using one helper. -/
set_option autoImplicit false
namespace R5KCollapse.Turn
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

theorem advance (r : Turn G H) (std : IsStd (forest T (j+1))) (g : Good T (j+1))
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

end R5KCollapse.Turn
