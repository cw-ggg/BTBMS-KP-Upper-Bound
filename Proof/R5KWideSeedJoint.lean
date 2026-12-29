import R5KWideSeed

/-! 每个请求的反射放置在目标位置选定之前固定。联合落点允许任意有限个不同控制边。 -/
set_option autoImplicit false
noncomputable section
namespace R5KWideSeed.Joint
open BTBMS QB.History.Phys R5KLowerRestart Route FairRun R5KFullRoute Frozen
open R5KLowerPrice.Bridge (ready)

structure Request where
  P : Route
  fair : P.Fair
  c : P.Name
  u : P.Name
  β : Cost P.Name
  ctrl : P.Edge c u β
  L : List P.Name
  lt : ∀ a ∈ L, a < u
  A : List P.Triple
  inside : ∀ e ∈ A, P.Edge e.1 e.2.1 e.2.2 ∧ e.2.1 < u
  T : List P.Pair
  ends : ∀ e ∈ T, P.Edge e.1 u e.2 ∧ P.Cheaper e.2 β

def transport (P : Route) : P.Name → X := (universal P).choose

theorem sim (P : Route) : Simulation P route (transport P) := (universal P).choose_spec.1

def liftEdge (P : Route) (e : P.Triple) : route.Triple :=
  (transport P e.1,transport P e.2.1,act (transport P) e.2.2)

namespace Request
variable (r : Request)

def copy : r.P.Name → r.P.Name := (batch r.fair r.ctrl r.L r.lt r.A r.inside r.T r.ends).choose

theorem reflect : r.P.Reflected r.c r.u r.L r.A r.T r.copy :=
  (batch r.fair r.ctrl r.L r.lt r.A r.inside r.T r.ends).choose_spec

def ledger : List route.Triple :=
  ((r.c,r.u,r.β) :: (r.A ++ r.T.map (fun e => (e.1,r.u,e.2)) ++
    r.P.reflected r.c r.copy r.A r.T)).map (liftEdge r.P)

theorem paid : ∀ a ∈ r.ledger, route.Edge a.1 a.2.1 a.2.2 := by
  intro a h
  obtain ⟨e,b,rfl⟩ := List.mem_map.mp h
  apply (sim r.P).map
  simp only [Route.reflected,List.mem_cons,List.mem_append,List.mem_map] at b
  rcases b with rfl | ((v | ⟨a,v,rfl⟩) | ⟨a,v,rfl⟩ | ⟨a,v,rfl⟩)
  · exact r.ctrl
  · exact (r.inside _ v).1
  · exact (r.ends _ v).1
  · exact r.reflect.edges _ v
  · exact r.reflect.terminal _ v
end Request

abbrev Cell := ℕ × D
abbrev place (x : Cell) := (stack x).val.val

def ShowAll (E : Forest) (i : Cell) (M : List Request) :=
  ∃ k, ∀ t ≥ k, ∃ F p, p ≠ [] ∧ follow E p = some F ∧ IsStd F ∧ F < E ∧
    active (3*i.1) route t i.2.val F ∧ route.Display t F (M.flatMap Request.ledger) ∧
    ∀ j : Cell, j = i ∨ order j i → ∃ q, Path F (place j) q ∧ follow E (p ++ q) = some (place j)

variable {i j : Cell} {E : Forest}

theorem can (l : order i j) : Can (place j) i.1 i.2 := by
  cases l with
  | left _ _ h => exact across h _ _
  | right _ h => exact within h _

theorem start (i : Cell) : Can ready i.1 i.2 :=
  .inl (R5KUpper.reach_le ready_std (NonemptyReach.single (cap_step _)).reach)

theorem showAll (s : IsStd E) (h : Can E i.1 i.2) (M : List Request) : ShowAll E i M := by
  obtain ⟨k,a⟩ := arrive s h
  have allPaid : ∀ e ∈ M.flatMap Request.ledger, route.Edge e.1 e.2.1 e.2.2 := by
    intro e h
    obtain ⟨r,_,u⟩ := List.mem_flatMap.mp h
    exact r.paid e u
  obtain ⟨b,w⟩ := eventually_all (R := fun d t => route.At t d.1 d.2.1 d.2.2)
    (M.flatMap Request.ledger) (fun d hd => (allPaid _ hd).eventually fair)
  refine ⟨max k b,fun t v => ?_⟩
  obtain ⟨F,l,g,⟨p,n,e⟩,z⟩ := a t ((le_max_left ..).trans v)
  have base : place i ≤ F := (block (3*i.1) route).least i.2 t ⟨F,g⟩ z
  refine ⟨F,p,n,e,g,l,z,display (real z) _ (w _ ((le_max_right ..).trans v)),?_⟩
  intro j r
  have u : place j ≤ F := by
    rcases r with rfl|k
    · exact base
    exact (show place j < place i from stack.map_rel_iff.mpr k).le.trans base
  obtain ⟨q,x⟩ := locate ⟨F,g⟩ (stack j).val u
  exact ⟨q,x,by rw [follow_append,e]; exact x.read.1⟩

theorem ShowAll.strict {M : List Request} (h : ShowAll E i M) : place i < E := by
  obtain ⟨k,u⟩ := h
  obtain ⟨_,_,_,_,_,l,_,_,v⟩ := u k le_rfl
  obtain ⟨_,e,_⟩ := v i (.inl rfl)
  exact e.read.2.trans_lt l

theorem joint_iff (M : List Request) : ShowAll (place j) i M ↔ order i j := by
  exact ⟨fun h => stack.map_rel_iff.mp h.strict,fun l => showAll (stack j).val.property (can l) M⟩

#print axioms Request.reflect
#print axioms showAll
#print axioms joint_iff
end R5KWideSeed.Joint
