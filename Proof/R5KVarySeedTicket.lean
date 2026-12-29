import R5KVarySeedResult
set_option autoImplicit false
noncomputable section
namespace R5KVarySeed.Game
open R5KLowerRestart R5KLowerRestart.FairRun R5KLowerGap BTBMS
open Route (Cost act)
variable {i j : ℕ} {f : ℕ → X} {p q : Key} {x y z : X}

/-- A single registered key has a finite, ordered interpretation at each use. -/
structure Ticket where
  size : ℕ
  label : ℕ → X

def Ticket.Live (a : Ticket) (p : Key) (x y : X) : Prop :=
  Early a.size a.label x ∧ Scoped a.size p ∧ route.Edge x y (cost a.label p)

def Paid (p : Key) (x y : X) := ∃ a : Ticket, a.Live p x y
abbrev Edge (n : ℕ) := Paid (J n)

theorem edge_iff : Edge i x y ↔ graph.edge (J i) x y := by
  constructor
  · rintro ⟨a,_,_,e⟩
    rw [cost_J] at e; exact e
  intro e
  refine ⟨⟨0,fun _ => x⟩,⟨fun _ _ _ l => (Nat.not_lt_zero _ l).elim,fun _ l => (Nat.not_lt_zero _ l).elim⟩,closed_J _,?_⟩
  rw [cost_J]; exact e

theorem lower (h : Edge i x y) (m : j ≤ i) : Edge j x y :=
  edge_iff.mpr (R5KFairCompile.lower (edge_iff.mp h) m)

theorem rungPay (e : Paid q x y) (l : J i ≤ q) : Edge i x y := by
  obtain ⟨a,h,s,e⟩ := e
  rcases l.eq_or_lt with rfl|lt
  · exact ⟨a,h,s,e⟩
  have cert := (Certificate.rung i).mono (Nat.zero_le a.size)
  exact ⟨a,h,cert.scope,Route.Edge.lower fair e (h.legal cert (prices.monotone (Nat.zero_le _)))
    (h.cheap cert.scope s lt)⟩

def Legal (p : Key) := J 0 ≤ p ∧ ∃ i, Certificate i p ∧ (i = 0 ∨ J 1 ≤ p)

theorem legalJ (n : ℕ) : Legal (J n) := ⟨prices.monotone (Nat.zero_le _),0,.rung n,.inl rfl⟩

theorem extendEarly (h : Early i f x) (e : Edge 1 x y) (n : ℕ) :
    ∃ g, Early (i+n) g x ∧ ∀ a, a < i → g a = f a := by
  induction n with
  | zero => exact ⟨f,h,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨g,u,fixed⟩ := ih
    let S := (Finset.range (i+n)).image g
    have low : ∀ a ∈ S, a < x := by
      intro a ha
      obtain ⟨k,m,rfl⟩ := Finset.mem_image.mp ha
      exact u.low k (Finset.mem_range.mp m)
    have k := edge_iff.mp e
    have lt := Route.Edge.lt (P:=route) (q:=fun _ => J 1) k
    obtain ⟨z,zx,_,late,_⟩ := R5KFairLevels.place k lt (prices (by decide : 0 < 1))
      (R5KFairCompile.lower k (Nat.le_succ _)) S low ∅
    refine ⟨fun a => if a < i+n then g a else z,⟨?_,?_⟩,?_⟩
    · intro a b ab bi
      rw [if_pos (show a < i+n by omega)]
      split
      next v => exact u.inc a b ab v
      exact late _ (Finset.mem_image.mpr ⟨a,Finset.mem_range.mpr (by omega),rfl⟩)
    · intro a ha
      split
      next v => exact u.low a v
      exact zx
    intro a ha
    exact (if_pos (show a < i+n by omega)).trans (fixed _ ha)

variable {a : Ticket}

theorem Ticket.Live.discount (e : a.Live q x y) (l : p < q) (leg : Legal p) :
    ∃ d : Ticket, d.Live p x y ∧ route.Cheaper (cost d.label p) (cost a.label q) := by
  obtain ⟨h,s,t⟩ := e
  obtain ⟨lo,i,c,z|r⟩ := leg
  · subst i
    have cert := c.mono (Nat.zero_le a.size)
    have lt := h.cheap cert.scope s l
    exact ⟨a,⟨h,cert.scope,Route.Edge.lower fair t (h.legal cert lo) lt⟩,lt⟩
  obtain ⟨g,w,fix⟩ := extendEarly h (y:=y) (rungPay ⟨a,h,s,t⟩ (r.trans l.le)) i
  have eq : cost g q = cost a.label q := by
    funext v
    exact s.eq (f:=v ∘ g) (g:=v ∘ a.label) fun k m => congrArg v (fix k m)
  have cert := c.mono (Nat.le_add_left i a.size)
  have lt := w.cheap cert.scope (s.mono (Nat.le_add_right _ _)) l
  rw [eq] at lt
  exact ⟨⟨_,g⟩,⟨w,cert.scope,Route.Edge.lower fair t (w.legal cert lo) lt⟩,lt⟩

def Ticket.names (a : Ticket) : Finset X := (Finset.range a.size).image a.label

theorem Ticket.Live.early (h : a.Live p x y) : ∀ b ∈ a.names, b < x := by
  intro b m
  obtain ⟨k,n,rfl⟩ := Finset.mem_image.mp m
  exact h.1.low _ (Finset.mem_range.mp n)

theorem Ticket.Live.copy {S : Finset X} {g : X → X} {u : X} (h : a.Live p x y)
    (m : StrictMonoOn g S) (hx : x ∈ S) (hs : a.names ⊆ S)
    (edge : route.Edge (g x) u (act g (cost a.label p))) : Paid p (g x) u := by
  have mem : ∀ k, k < a.size → a.label k ∈ S := fun k l =>
    hs (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr l,rfl⟩)
  exact ⟨⟨a.size,g ∘ a.label⟩,⟨fun i j l r => m (mem _ (l.trans r)) (mem _ r) (h.1.inc i j l r),
    fun i l => m (mem _ l) hx (h.1.low i l)⟩,h.2.1,edge⟩

#print axioms edge_iff
#print axioms Ticket.Live.discount
end R5KVarySeed.Game
