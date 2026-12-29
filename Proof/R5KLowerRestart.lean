import R5KLowerRestartExample
import R5KLowerRestartWorld
import R5KLowerPriceBridge

/-! The only module of this directory that imports the native lowering bridge.
The graph and the physical simulations below share one schedule. -/
set_option autoImplicit false
namespace R5KLowerRestart
open BTBMS QB.History.Phys Ordinal
open GapStudy.Separation OmegaY.PTO.Gap.Thin
open R5KLowerGap (Graph Restart tip fourth rho)

namespace Route
variable {P : Route}

def physical (P : Route) : Restart P.last := by
  letI := R5KLowerPrice.Bridge.native
  exact P.restart

theorem unchanged (P : Route) : P.physical.active = P.active ∧ P.physical.born = Name.born :=
  ⟨rfl,rfl⟩

/-- This is simultaneous, on one standard forest after an arbitrarily late
change of mark. The conclusion is already another restart configuration. -/
theorem native_batch {E : Forest} {s : ℕ} {x y c u : P.Name} {β : Cost P.Name}
    (fair : P.Fair) (h : P.physical.active s x E) (st : IsStd E) (l : y < x)
    (ctrl : P.Edge c u β) (L : List P.Name) (lt : ∀ a ∈ L, a < u)
    (A : List P.Triple) (inside : ∀ e ∈ A, P.Edge e.1 e.2.1 e.2.2 ∧ e.2.1 < u)
    (D : List P.Pair) (ends : ∀ e ∈ D, P.Edge e.1 u e.2 ∧ P.Cheaper e.2 β) :
    ∃ f, P.Reflected c u L A D f ∧ ∃ t₀, ∀ t ≥ t₀, ∃ F,
      NonemptyReach E F ∧ IsStd F ∧ P.physical.active t y F ∧
      P.Display t F ((c,u,β) :: (A ++ (D.map fun e => (e.1,u,e.2)) ++ P.reflected c f A D)) := by
  letI := R5KLowerPrice.Bridge.native
  exact batch_switch fair h st l ctrl L lt A inside D ends
end Route

namespace FairRun
open Route
noncomputable section

theorem joint : graph.Batch ∧ ∃ r : Restart b, r.active = route.active ∧
    r.born = Name.born ∧ route.Fair := ⟨batches,route.physical,rfl,rfl,fair⟩

theorem mixed (n : ℕ) : ∃ (x : X) (f : X → X),
    f x = x ∧ x < f a ∧ f a < a ∧ variableFee (f a) ≠ variableFee a ∧
    route.Edge x (f a) (variableFee x) ∧ route.Edge (f a) a (variableFee (f a)) ∧
    graph.edge (R5KLowerGap.J n) x (f a) ∧ graph.edge (R5KLowerGap.J n) (f a) a ∧
    ∃ t₀, ∀ t ≥ t₀, ∃ F, NonemptyReach R5KLowerGap.star F ∧
      IsStd F ∧ route.physical.active t x F ∧ route.Display t F (ledger x n f) := by
  letI := R5KLowerPrice.Bridge.native
  exact two n

/-- One pair handles every legal weaker request up to the specified tier,
including requests supported by names which first appear at a later stage. -/
theorem bank (n : ℕ) : ∃ p v : Set.Iio b, p < v ∧ v < graph.a ∧
    graph.edge (R5KLowerGap.J n) p.val v.val ∧
    ∀ q, route.Legal p.val q → route.Cheaper q (fun _ => R5KLowerGap.J n) →
      route.Edge p.val v.val q := by
  obtain ⟨p,v,l,m,e⟩ := graph.pair n
  exact ⟨p,v,l,m,e,fun _ h k => Edge.lower fair e h k⟩

abbrev order (ac : Acc BTBMS.Std.lt tip) := (route.physical.bound ac).choose

theorem fits (ac : Acc BTBMS.Std.lt tip) :
    @Ordinal.type _ (· < ·) (order ac) ≤ rho ac := (route.physical.bound ac).choose_spec

theorem fromTrees (ac : Acc BTBMS.Std.lt tip)
    (trees : R5KLowerGap.Record.FromTrees (graph.Script (order ac))) :
    Bare.pto Schema.KNamed < rho ac := Graph.fromTrees ac route.physical trees

theorem strict_bound (o : IsWellOrder BTBMS.Std BTBMS.Std.lt)
    (compile : R5KUpper.Compile (graph.Script (order (o.wf.apply tip)))) :
    letI := o
    Bare.pto Schema.KNamed < typein BTBMS.Std.lt tip ∧
    typein BTBMS.Std.lt tip < typein BTBMS.Std.lt fourth ∧
    typein BTBMS.Std.lt fourth < type BTBMS.Std.lt :=
  Graph.full o route.physical compile

#print axioms Route.native_batch
#print axioms joint
#print axioms mixed
#print axioms bank
#print axioms fits
#print axioms fromTrees
#print axioms strict_bound
end
end FairRun
end R5KLowerRestart
