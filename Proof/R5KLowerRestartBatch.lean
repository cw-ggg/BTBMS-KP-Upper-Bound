import R5KLowerRestartReflect

/- Outer construction adapted from ../collapse to literal dynamic keys. -/
/-! Reflect an arbitrary finite batch of true limit edges. Their original
stages, witnesses, and label supports need not agree. -/
set_option autoImplicit false
namespace R5KLowerRestart.Route
open QB QB.History QB.History.Phys Price
variable {s : ℕ} {P : Route} {c u : P.Name} {β : Cost P.Name}

theorem pull {i j : ℕ} {p : Price} {q : Cost P.Name}
    (h : Paid (P.graph s) i j p) (w : q = roll (P.node s) p) (g : ℕ → P.Name) :
    act (fun x => g (P.pos x s)) q = roll g p := by
  funext u
  exact inverse h w (u ∘ g)

abbrev Pair (P : Route) := P.Name × Cost P.Name
abbrev Triple (P : Route) := P.Name × P.Name × Cost P.Name

theorem prepare {p : Price} (w : β (fun x => P.pos x s) = p.key) (D : List P.Pair)
    (ds : ∀ e ∈ D, P.At s e.1 u e.2 ∧ e.2 (fun x => P.pos x s) < β (fun x => P.pos x s)) :
    ∃ L : Line, (∀ e ∈ L, Paid (P.graph s) e.1 (P.pos u s) e.2 ∧ e.2 < p) ∧
      ∀ e ∈ D, e.1.born ≤ s ∧ ∃ q, (P.pos e.1 s,q) ∈ L ∧ Paid (P.graph s) (P.pos e.1 s) (P.pos u s) q ∧ e.2 = roll (P.node s) q := by
  induction D with
  | nil => exact ⟨[],by simp⟩
  | cons e D ih =>
    obtain ⟨⟨a,_,q,k,m⟩,l⟩ := ds _ List.mem_cons_self
    rw [eval k m,w] at l
    obtain ⟨L,j,r⟩ := ih fun x hx => ds _ (List.mem_cons_of_mem _ hx)
    refine ⟨(P.pos e.1 s,q)::L,List.forall_mem_cons.mpr ⟨⟨k,l⟩,j⟩,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨a,q,List.mem_cons_self,k,m⟩
    obtain ⟨b,u,d,h⟩ := r x hx
    exact ⟨b,u,List.mem_cons_of_mem _ d,h⟩

structure Reflected (P : Route) (c u : P.Name) (points : List P.Name)
    (internal : List P.Triple) (ends : List P.Pair) (f : P.Name → P.Name) : Prop where
  mono : ∀ a ∈ points, ∀ b ∈ points, a < b → f a < f b
  below : ∀ a ∈ points, f a < c
  fixed : ∀ a ∈ points, a < c → f a = a
  left : ∀ a ∈ points, f a ≤ a
  edges : ∀ e ∈ internal, P.Edge (f e.1) (f e.2.1) (act f e.2.2)
  terminal : ∀ e ∈ ends, P.Edge (f e.1) c (act f e.2)

theorem batch (h : P.Fair) (ctrl : P.Edge c u β)
    (points : List P.Name) (lt : ∀ a ∈ points, a < u)
    (internal : List P.Triple) (inside : ∀ e ∈ internal, P.Edge e.1 e.2.1 e.2.2 ∧ e.2.1 < u)
    (D : List P.Pair) (ends : ∀ e ∈ D, P.Edge e.1 u e.2 ∧ P.Cheaper e.2 β) :
    ∃ f, P.Reflected c u points internal D f := by
  obtain ⟨s₀,k⟩ := ctrl.eventually h
  obtain ⟨s₁,j⟩ := eventually_all (R := fun a t => a.born ≤ t) points (fun a _ => ⟨a.born,fun _ l => l⟩)
  obtain ⟨s₂,r⟩ := eventually_all (R := fun e t => P.At t e.1 e.2.1 e.2.2) internal
    (fun e he => (inside e he).1.eventually h)
  obtain ⟨s₃,m⟩ := eventually_all (R := fun e t => P.At t e.1 u e.2) D
    (fun e he => (ends e he).1.eventually h)
  obtain ⟨s₄,y⟩ := eventually_all (R := fun (e : P.Pair) t =>
    e.2 (fun x => P.pos x t) < β (fun x => P.pos x t)) D (fun e he => (ends e he).2)
  let s := s₀+s₁+s₂+s₃+s₄
  obtain ⟨hc,hu,p,a,w⟩ := k s (by dsimp [s]; omega)
  have born := j s (by dsimp [s]; omega)
  have int := r s (by dsimp [s]; omega)
  have ds := m s (by dsimp [s]; omega)
  have v := eval a w
  obtain ⟨L,l,b⟩ := prepare v D fun e he => ⟨ds e he,y s (by dsimp [s]; omega) e he⟩
  let J : Job := ⟨P.pos c s,P.pos u s,p,L⟩
  have z : mark < p := by obtain ⟨_,_,_,_,z⟩ := a; exact z
  obtain ⟨g,d⟩ := P.reflect h (J := J) (s := s) ⟨z,a,l⟩
  let f (x : P.Name) := g (P.pos x s)
  have small : ∀ x ∈ points, P.pos x s < J.u := fun x hx =>
    (lt_at (born _ hx) hu).mp (lt x hx)
  refine ⟨f,⟨fun x hx y hy e => d.mono ((lt_at (born _ hx) (born _ hy)).mp e) (small y hy),
    ?_,?_,?_,?_,?_⟩⟩
  · intro x hx
    exact (d.below _ (small _ hx)).trans_eq (node_pos hc)
  · intro x hx e
    exact (d.fixed _ ((lt_at (born _ hx) hc).mp e)).trans (node_pos (born _ hx))
  · intro x hx
    exact (d.left _ (small _ hx)).trans_eq (node_pos (born _ hx))
  · intro e he
    obtain ⟨_,i,q,t,y⟩ := int e he
    have r := d.internal t ((lt_at i hu).mp (inside e he).2)
    rw [← pull t y g] at r
    exact r
  · intro e he
    obtain ⟨_,q,t,m,y⟩ := b e he
    have r := d.endpoints t
    rw [← pull m y g,show P.node s J.c = c from node_pos hc] at r
    exact r

#print axioms batch
end R5KLowerRestart.Route
