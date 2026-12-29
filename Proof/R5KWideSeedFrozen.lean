import R5KWideSeedActive
import R5KLowerPriceAddress

/-! 逐次保留冻结列。推进和换名沿用 R5KLowerRestartTurn 的同一物理见证。 -/
set_option autoImplicit false
namespace R5KWideSeed.Frozen
open BTBMS QB QB.History QB.History.Phys R5KLowerRestart Price
open R5KLowerPrice.Bridge (supply stackCol)

def line : Tape
  | 0 => []
  | i+1 => [(i,Price.top)]

def Hold (d : ℕ) (T : Tape) (z : Site) := d ≤ z 0 ∧ Left line T (d+1)

variable {d j t n x y : ℕ} {T S U : Tape} {z w : Site} {G H : Stage} {E : Forest}

theorem Hold.next (b : Hold d T z) (l : z 0 < j) (a : Left T U j) : Hold d U z :=
  ⟨b.1,fun i u => (a i (by have := b.1; omega)).trans (b.2 _ u)⟩

def Live (d : ℕ) (G : Stage) (x : ℕ) (E : Forest) := ∃ T z t j,
  Hold d T z ∧ E = forest T (j+1) ∧ Good T (j+1) ∧ Board T G z t x ∧ Link T mark j t

def Work (d : ℕ) (G : Stage) (x n : ℕ) (E : Forest) := ∃ T z t j,
  Hold d T z ∧ E = forest T (j+1) ∧ Good T (j+1) ∧ Board T G z t x ∧ Crew T t n j

theorem Live.start [Lower] (a : Live d G x E) (std : IsStd E) (u : x < G.width) (n : ℕ) :
    ∃ F, NonemptyReach E F ∧ Work d G x (n+1) F := by
  obtain ⟨T,z,t,j,b,rfl,g,r,s⟩ := a
  obtain ⟨U,i,l,k,v,p⟩ := refill std g s n
  exact ⟨_,p,U,z,t,i,b.next ((r.early 0 (by omega)).trans s.lt) l,rfl,v,r.left l s.lt,k⟩

theorem Work.step [Lower] (h : Work d G x (n+1) E) (std : IsStd E) (r : Turn G H) :
    ∃ F, NonemptyReach E F ∧ Work d H (r.old x) n F := by
  obtain ⟨T,z,t,j,fixed,rfl,g,d,crew⟩ := h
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
  have j0 := (z.monotone (Nat.zero_le _)).trans_lt ju
  have freeze := (fixed.next j0 a.left).next j0 u.left
  exact ⟨_,a.path.reach.then_pos (pos_trans u.path (trim le (u.path.reach.std st))),
    U,w,_,_,⟨by rw [m.keep 0 ((Nat.zero_le _).trans_lt r.lt)]; exact freeze.1,freeze.2⟩,
    rfl,fun _ e => u.good _ (e.trans_le le),copy.result,(h.left a.left lt).send u.image lt⟩

theorem Work.switch [Lower] (h : Work d G x (n+1) E) (std : IsStd E) (u : x < G.width) (l : y < x) :
    ∃ F, NonemptyReach E F ∧ Live d G y F := by
  obtain ⟨T,z,t,j,fixed,rfl,g,d,crew⟩ := h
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
  have j0 := (d.early 0 (by omega)).trans jt
  exact ⟨_,a.path.reach.then_pos (pos_trans v.path (trim le (v.path.reach.std st))),
    U,z,j,_,(fixed.next j0 a.left).next j0 v.left,rfl,fun _ e => v.good _ (e.trans_le le),next,fresh⟩

open Route
variable {s t : ℕ} {P : Route} {a b : P.Name}
theorem wait [Lower] (hs : a.born ≤ s) (le : s ≤ t) (std : IsStd E) (k : ℕ)
    (h : Work d (P.graph s) (P.pos a s) (k+(t-s)) E) :
    ∃ F, Reach E F ∧ Work d (P.graph t) (P.pos a t) k F := by
  induction t, le using Nat.le_induction generalizing k with
  | base => exact ⟨_,⟨[],rfl⟩,by simpa using h⟩
  | succ t e ih =>
    rw [show k+(t+1-s) = (k+1)+(t-s) by omega] at h
    obtain ⟨F,p,r⟩ := ih (k+1) h
    obtain ⟨G,q,d⟩ := r.step (p.std std) (P.step t)
    rw [next (hs.trans e)]
    exact ⟨_,p.trans q.reach,d⟩

def active (d : ℕ) (P : Route) (s : ℕ) (a : P.Name) (E : Forest) :=
  a.born ≤ s ∧ Live d (P.graph s) (P.pos a s) E

theorem change_name [Lower] (h : active d P s a E) (std : IsStd E) (l : b < a) (le : s ≤ t)
    (hb : b.born ≤ t) : ∃ F, NonemptyReach E F ∧ active d P t b F := by
  obtain ⟨G,p,w⟩ := h.2.start std (width h.1) (t-s)
  rw [Nat.add_comm (t-s) 1] at w
  obtain ⟨H,q,d⟩ := wait h.1 le (p.reach.std std) 1 w
  have ha := h.1.trans le
  obtain ⟨F,u,f⟩ := d.switch (q.std (p.reach.std std)) (width ha) ((lt_at hb ha).mp l)
  exact ⟨_,(p.reach.trans q).then_pos u,hb,f⟩

#print axioms change_name
end R5KWideSeed.Frozen
