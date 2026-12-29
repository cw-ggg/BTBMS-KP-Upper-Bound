import R5KFullRouteCover

/-! Simultaneous interpretation of a whole route. No fairness or finiteness
assumption on the source registers is used. -/
set_option autoImplicit false
noncomputable section
namespace R5KFullRoute
open R5KLowerRestart R5KLowerRestart.Route Price Ordinal
variable {P Q : Route} {x y : P.Name}

structure Simulation (Q P : Route) (z : Q.Name → P.Name) : Prop where
  mono : StrictMono z
  map : ∀ {a b q}, Q.Edge a b q → P.Edge (z a) (z b) (act z q)

theorem extend (fair : P.Fair) {s : ℕ → P.Name} (init : Realized (Q.graph 0) s) :
    ∃ z : Q.Name → P.Name, Simulation Q P z ∧ ∀ i, i < (Q.graph 0).width → z (Q.node 0 i) = s i := by
  let A (t) := {w : ℕ → P.Name // Realized (Q.graph t) w}
  let step (t) (w : A t) := Realized.next fair w.property (Q.step t)
  let u : ∀ t, A t := Nat.rec (motive := A) ⟨s,init⟩ fun t w =>
    ⟨(step t w).choose,(step t w).choose_spec.1⟩
  let z (a : Q.Name) := (u a.born).val a.original
  have sync (a : Q.Name) {t} (l : a.born ≤ t) : z a = (u t).val (Q.pos a t) := by
    induction t, l using Nat.le_induction with
    | base => rw [begins]
    | succ t h ih => rw [next h,ih]; exact ((step t (u t)).choose_spec.2 _).symm
  have node (t i) (h : i < (Q.graph t).width) : z (Q.node t i) = (u t).val i := by
    obtain ⟨a,b⟩ := Q.node_spec h
    rw [sync _ a,b]
  refine ⟨z,⟨?_,?_⟩,node 0⟩
  · intro a b l
    have h := le_max_left a.born b.born
    have k := le_max_right a.born b.born
    rw [sync _ h,sync _ k]
    exact ((u _).property.model fair).inc _ _ ((lt_at h k).mp l) (width k)
  rintro a b q ⟨t,i,j,p,e,rfl,rfl,rfl⟩
  have h := e.bounds.1.trans e.bounds.2
  have eq : act z (roll (Q.node t) p) = roll (u t).val p :=
    agree (z := z ∘ Q.node t) e.1 fun k l => node t k (l.trans_le h)
  rw [node t i h,node t j e.bounds.2,eq]
  exact ((u t).property.model fair).paid fair e

theorem embed (Q : Route) (fair : P.Fair) (edge : P.Edge x y (fun _ => Price.top.key)) :
    ∃ z : Q.Name → P.Name, Simulation Q P z ∧ z (Q.node 0 0) = x ∧ z Q.last = y := by
  obtain ⟨z,r,h⟩ := extend (Q := Q) fair (root Q.start edge)
  refine ⟨z,r,h 0 (by rw [Q.start.width]; decide),?_⟩
  have one : Q.node 0 1 = Q.last := node_pos (a := Q.last) (t := 0) le_rfl
  rw [← one]; exact h 1 (by rw [Q.start.width]; decide)

theorem universal (Q : Route) : ∃ z : Q.Name → FairRun.X, Simulation Q FairRun.route z ∧
    z (Q.node 0 0) = FairRun.a ∧ z Q.last = FairRun.b :=
  embed Q FairRun.fair FairRun.graph.initial

abbrev OT (P : Route) (o : IsWellOrder (Set.Iio P.last) (· < ·)) :=
  @Ordinal.type _ (· < ·) o

theorem bound (Q : Route) (fair : P.Fair) (edge : P.Edge x P.last (fun _ => Price.top.key))
    (p : IsWellOrder (Set.Iio P.last) (· < ·)) (q : IsWellOrder (Set.Iio Q.last) (· < ·)) :
    OT Q q ≤ OT P p := by
  letI := p
  letI := q
  obtain ⟨z,m,_,b⟩ := embed Q fair edge
  let f (a : Set.Iio Q.last) : Set.Iio P.last := ⟨z a.val,(m.mono a.property).trans_eq b⟩
  exact (RelEmbedding.ofMonotone (r := (· < ·)) (s := (· < ·)) f (fun _ _ h => m.mono h)).ordinal_type_le

theorem invariant (f : P.Fair) (edge : P.Edge x P.last (fun _ => Price.top.key))
    (p : IsWellOrder (Set.Iio P.last) (· < ·))
    (q : IsWellOrder (Set.Iio FairRun.b) (· < ·)) : OT P p = OT FairRun.route q :=
  le_antisymm (bound P FairRun.fair FairRun.graph.initial q p) (bound _ f edge p q)

#print axioms universal
#print axioms invariant
end R5KFullRoute
