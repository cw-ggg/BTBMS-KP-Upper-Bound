import R5KTriplePrice

/-! A finite list of paths requires only a finite list of single edges.
Only the last edge of a path into d is an endpoint request. -/
set_option autoImplicit false
namespace R5KTriple
open QB QB.History R5KCollapse R5KCollapse.Route
variable {n : ℕ} {P : Route n} {q β : Word P.Name} {a b c d : P.Name}

def Limit (d : P.Name) (β : Word P.Name) (b : P.Name) (q : Word P.Name) :=
  b < d ∨ b = d ∧ Cheaper q β

def Input (d : P.Name) (β : Word P.Name) (t : P.Triple) : Prop :=
  P.Edge t.1 t.2.1 t.2.2 ∧ Limit d β t.2.1 t.2.2

noncomputable def dst (c d : P.Name) (f : P.Name → P.Name) (b : P.Name) :=
  if b = d then c else f b

def Copy (c d : P.Name) (f : P.Name → P.Name) (t : P.Triple) : Prop :=
  P.Edge (f t.1) (dst c d f t.2.1) (rename f t.2.2)

theorem E.request (e : E P q a b) (l : Limit d β b q) :
    ∃ L : List P.Triple, (∀ t ∈ L, Input d β t) ∧ ∀ c f, (∀ t ∈ L, Copy c d f t) →
      E P (rename f q) (f a) (dst c d f b) := by
  induction e with
  | single h =>
    refine ⟨[(a,_,q)],?_,fun _ _ m => .single (m _ List.mem_cons_self)⟩
    exact List.forall_mem_cons.mpr ⟨⟨h,l⟩,by simp⟩
  | @tail y z t h ih =>
    have k : y < d := (edge_lt h).trans_le (l.elim LT.lt.le fun v => v.1.le)
    obtain ⟨L,r,s⟩ := ih (.inl k)
    refine ⟨(y,z,q)::L,List.forall_mem_cons.mpr ⟨⟨h,l⟩,r⟩,?_⟩
    intro c f m
    have w := s c f fun _ hx => m _ (List.mem_cons_of_mem _ hx)
    rw [dst,if_neg k.ne] at w
    exact Relation.TransGen.tail w (m _ List.mem_cons_self)

theorem requests (L : List P.Triple)
    (h : ∀ t ∈ L, E P t.2.2 t.1 t.2.1 ∧ Limit d β t.2.1 t.2.2) :
    ∃ R : List P.Triple, (∀ t ∈ R, Input d β t) ∧ ∀ c f, (∀ t ∈ R, Copy c d f t) →
      ∀ t ∈ L, E P (rename f t.2.2) (f t.1) (dst c d f t.2.1) := by
  induction L with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons t L ih =>
    obtain ⟨e,l⟩ := h _ List.mem_cons_self
    obtain ⟨R,r,u⟩ := e.request l
    obtain ⟨T,s,v⟩ := ih fun _ hx => h _ (List.mem_cons_of_mem _ hx)
    refine ⟨R ++ T,fun x hx => (List.mem_append.mp hx).elim (r x) (s x),?_⟩
    intro c f m
    exact List.forall_mem_cons.mpr ⟨u c f fun _ hx => m _ (List.mem_append_left _ hx),
      v c f fun _ hx => m _ (List.mem_append_right _ hx)⟩

theorem reflect_batch (fair : P.Fair) (ctrl : P.Edge c d β) (high : Cheaper (Z 0) β)
    (S : Finset P.Name) (lt : ∀ a ∈ S, a < d) (L : List P.Triple)
    (h : ∀ t ∈ L, E P t.2.2 t.1 t.2.1 ∧ Limit d β t.2.1 t.2.2) :
    ∃ f : P.Name → P.Name, (∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) ∧
      (∀ a ∈ S, f a < c) ∧ (∀ a ∈ S, a < c → f a = a) ∧ (∀ a ∈ S, f a ≤ a) ∧
      ∀ t ∈ L, E P (rename f t.2.2) (f t.1) (dst c d f t.2.1) := by
  obtain ⟨R,r,u⟩ := requests L h
  let T := R.filter fun x => decide (x.2.1 < d)
  let D := (R.filter fun x => decide (x.2.1 = d)).map fun x => (x.1,x.2.2)
  have tin : ∀ t ∈ T, P.Edge t.1 t.2.1 t.2.2 ∧ t.2.1 < d := by
    intro t ht
    obtain ⟨h₀,h₁⟩ := List.mem_filter.mp ht
    exact ⟨(r t h₀).1,of_decide_eq_true h₁⟩
  have dout : ∀ t ∈ D, P.Edge t.1 d t.2 ∧ Cheaper t.2 β := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    obtain ⟨h₀,h₁⟩ := List.mem_filter.mp hx
    have eq : x.2.1 = d := of_decide_eq_true h₁
    exact ⟨eq ▸ (r x h₀).1,((r x h₀).2.resolve_left eq.not_lt).2⟩
  obtain ⟨f,a⟩ := batch fair ctrl high S.toList (fun _ h₀ => lt _ (Finset.mem_toList.mp h₀)) T tin D dout
  refine ⟨f,fun _ i _ j => a.mono _ (Finset.mem_toList.mpr i) _ (Finset.mem_toList.mpr j),
    fun _ i => a.below _ (Finset.mem_toList.mpr i),fun _ i => a.fixed _ (Finset.mem_toList.mpr i),
    fun _ i => a.left _ (Finset.mem_toList.mpr i),u c f ?_⟩
  intro t ht
  unfold Copy dst
  split
  next eq => exact a.terminal (t.1,t.2.2) (List.mem_map.mpr ⟨t,List.mem_filter.mpr
      ⟨ht,decide_eq_true eq⟩,rfl⟩)
  next ne =>
    have k := (r _ ht).2.resolve_right fun e => ne e.1
    exact a.edges t (List.mem_filter.mpr ⟨ht,decide_eq_true k⟩)

end R5KTriple
