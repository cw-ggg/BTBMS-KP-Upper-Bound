import R5KLowerRestartGraph

/-! Read original and reflected edges simultaneously on an actual standard
forest. The result after switching is itself eligible for another switch. -/
set_option autoImplicit false
namespace R5KLowerRestart
open BTBMS QB.History.Phys Price

def Pointer (E : Forest) (q : Key) (j i : ℕ) : Prop :=
  ∃ A H, E.cols[j]? = some A ∧ (i,H) ∈ A ∧ i < j ∧ q ≤ relKey j H

abbrev Trace (E : Forest) (q : Key) := Relation.TransGen (Pointer E q)

theorem Link.physical {T : Tape} {n i j : ℕ} {p : Price} (h : Link T p j i)
    (g : Good T n) (l : j < n) : Trace (forest T n) p.key j i := by
  have one {a b : ℕ} {q : Price} (m : (b,q) ∈ T a) (lt : b < a)
      (r : p ≤ q) (e : a < n) : Pointer (forest T n) p.key a b := by
    have f : FitsAt a q := ((g _ e).early _ m).2
    exact ⟨_,decode a q.key,tape_get e,List.mem_map_of_mem (f := fun h : Head =>
      (h.1,decode a h.2.key)) m,lt,by rw [keyOf f]; exact r⟩
  induction h with
  | one m k r => exact .single (one m k r l)
  | more m k r _ ih => exact .head (one m k r l) (ih (k.trans l))

namespace Route
variable {P : Route} {x y : P.Name} {s t : ℕ} {E : Forest}

def Visible (P : Route) (E : Forest) (w : P.Name → ℕ) (d : P.Triple) :=
  Trace E (d.2.2 w) (w d.2.1) (w d.1)

def Display (P : Route) (t : ℕ) (E : Forest) (D : List P.Triple) :=
  ∃ z : Site, ∀ d ∈ D, P.Visible E (fun a => z (P.pos a t)) d

theorem display (h : P.active t x E) (D : List P.Triple)
    (a : ∀ d ∈ D, P.At t d.1 d.2.1 d.2.2) : P.Display t E D := by
  obtain ⟨_,T,z,u,j,rfl,g,r,m⟩ := h
  refine ⟨z,?_⟩
  intro d hd
  obtain ⟨_,_,p,l,w⟩ := a d hd
  unfold Visible
  rw [inverse l w z]
  exact (r.paid l).physical g ((r.early _ l.bounds.2).trans (m.lt.trans (Nat.lt_succ_self _)))

theorem together [Lower] (fair : P.Fair) (h : P.active s x E) (st : IsStd E)
    (l : y < x) (D : List P.Triple) (ok : ∀ d ∈ D, P.Edge d.1 d.2.1 d.2.2) :
    ∃ t₀, ∀ t ≥ t₀, ∃ F, NonemptyReach E F ∧ IsStd F ∧ P.active t y F ∧ P.Display t F D := by
  obtain ⟨k,r⟩ := eventually_all (R := fun d t => P.At t d.1 d.2.1 d.2.2) D
    (fun d hd => (ok _ hd).eventually fair)
  refine ⟨s+y.born+k,?_⟩
  intro t ht
  obtain ⟨F,p,g⟩ := change_name (t := t) h st l (by omega) (by omega)
  exact ⟨F,p,p.reach.std st,g,display g D (r t (by omega))⟩

def reflected (P : Route) (c : P.Name) (f : P.Name → P.Name) (A : List P.Triple)
    (D : List P.Pair) : List P.Triple :=
  (A.map fun e => (f e.1,f e.2.1,act f e.2.2)) ++ (D.map fun e => (f e.1,c,act f e.2))

/-- A simultaneous native realization, retaining the old facts as well. -/
theorem batch_switch [Lower] {c u : P.Name} {β : Cost P.Name} (fair : P.Fair)
    (h : P.active s x E) (st : IsStd E) (l : y < x) (ctrl : P.Edge c u β)
    (L : List P.Name) (lt : ∀ a ∈ L, a < u)
    (A : List P.Triple) (inside : ∀ e ∈ A, P.Edge e.1 e.2.1 e.2.2 ∧ e.2.1 < u)
    (D : List P.Pair) (ends : ∀ e ∈ D, P.Edge e.1 u e.2 ∧ P.Cheaper e.2 β) :
    ∃ f, P.Reflected c u L A D f ∧ ∃ t₀, ∀ t ≥ t₀, ∃ F,
      NonemptyReach E F ∧ IsStd F ∧ P.active t y F ∧
      P.Display t F ((c,u,β) :: (A ++ (D.map fun e => (e.1,u,e.2)) ++ P.reflected c f A D)) := by
  obtain ⟨f,r⟩ := batch fair ctrl L lt A inside D ends
  refine ⟨f,r,together fair h st l _ ?_⟩
  intro e he
  simp only [reflected,List.mem_cons,List.mem_append,List.mem_map] at he
  rcases he with rfl | ((v | ⟨a,v,rfl⟩) | ⟨a,v,rfl⟩ | ⟨a,v,rfl⟩)
  · exact ctrl
  · exact (inside _ v).1
  · exact (ends _ v).1
  · exact r.edges _ v
  · exact r.terminal _ v

#print axioms batch_switch
end Route
end R5KLowerRestart
