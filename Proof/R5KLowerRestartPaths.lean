import R5KLowerRestartLeft

/- First stage adapted from ../triple. The controller itself may be a path. -/

/-! A finite list of paths requires only a finite list of single edges.
Only the last edge of a path into d is an endpoint request. -/
set_option autoImplicit false
namespace R5KLowerRestart.Route

variable {P : Route} {q β : Cost P.Name} {a b c d : P.Name}

def Limit (d : P.Name) (β : Cost P.Name) (b : P.Name) (q : Cost P.Name) :=
  b < d ∨ b = d ∧ P.Cheaper q β

def Input (d : P.Name) (β : Cost P.Name) (t : P.Triple) : Prop :=
  P.Edge t.1 t.2.1 t.2.2 ∧ Limit d β t.2.1 t.2.2

noncomputable def dst (c d : P.Name) (f : P.Name → P.Name) (b : P.Name) :=
  if b = d then c else f b

def Copy (c d : P.Name) (f : P.Name → P.Name) (t : P.Triple) : Prop :=
  P.Edge (f t.1) (dst c d f t.2.1) (act f t.2.2)

theorem E.request (e : E P q a b) (l : Limit d β b q) :
    ∃ L : List P.Triple, (∀ t ∈ L, Input d β t) ∧ ∀ c f, (∀ t ∈ L, Copy c d f t) →
      E P (act f q) (f a) (dst c d f b) := by
  induction e with
  | single h =>
    refine ⟨[(a,_,q)],?_,fun _ _ m => .single (m _ List.mem_cons_self)⟩
    exact List.forall_mem_cons.mpr ⟨⟨h,l⟩,by simp⟩
  | @tail y z t h ih =>
    have k : y < d := (Edge.lt h).trans_le (l.elim LT.lt.le fun v => v.1.le)
    obtain ⟨L,r,s⟩ := ih (.inl k)
    refine ⟨(y,z,q)::L,List.forall_mem_cons.mpr ⟨⟨h,l⟩,r⟩,?_⟩
    intro c f m
    have w := s c f fun _ hx => m _ (List.mem_cons_of_mem _ hx)
    rw [dst,if_neg k.ne] at w
    exact Relation.TransGen.tail w (m _ List.mem_cons_self)

theorem requests (L : List P.Triple)
    (h : ∀ t ∈ L, E P t.2.2 t.1 t.2.1 ∧ Limit d β t.2.1 t.2.2) :
    ∃ R : List P.Triple, (∀ t ∈ R, Input d β t) ∧ ∀ c f, (∀ t ∈ R, Copy c d f t) →
      ∀ t ∈ L, E P (act f t.2.2) (f t.1) (dst c d f t.2.1) := by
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

theorem reflect_batch (fair : P.Fair) (ctrl : P.Edge c d β)
    (S : Finset P.Name) (lt : ∀ a ∈ S, a < d) (L : List P.Triple)
    (h : ∀ t ∈ L, E P t.2.2 t.1 t.2.1 ∧ Limit d β t.2.1 t.2.2) :
    ∃ f : P.Name → P.Name, (∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) ∧
      (∀ a ∈ S, f a < c) ∧ (∀ a ∈ S, a < c → f a = a) ∧ (∀ a ∈ S, f a ≤ a) ∧
      ∀ t ∈ L, E P (act f t.2.2) (f t.1) (dst c d f t.2.1) := by
  obtain ⟨R,r,u⟩ := requests L h
  let T := R.filter fun x => decide (x.2.1 < d)
  let D := (R.filter fun x => decide (x.2.1 = d)).map fun x => (x.1,x.2.2)
  have tin : ∀ t ∈ T, P.Edge t.1 t.2.1 t.2.2 ∧ t.2.1 < d := by
    intro t ht
    obtain ⟨h₀,h₁⟩ := List.mem_filter.mp ht
    exact ⟨(r t h₀).1,of_decide_eq_true h₁⟩
  have dout : ∀ t ∈ D, P.Edge t.1 d t.2 ∧ P.Cheaper t.2 β := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    obtain ⟨h₀,h₁⟩ := List.mem_filter.mp hx
    have eq : x.2.1 = d := of_decide_eq_true h₁
    exact ⟨eq ▸ (r x h₀).1,((r x h₀).2.resolve_left eq.not_lt).2⟩
  obtain ⟨f,a⟩ := batch fair ctrl S.toList (fun _ h₀ => lt _ (Finset.mem_toList.mp h₀)) T tin D dout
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



def Request (d : P.Name) (β : Cost P.Name) (t : P.Triple) :=
  P.E t.2.2 t.1 t.2.1 ∧ Limit d β t.2.1 t.2.2

/-- Collect finite supports for the prices that will become endpoint requests
on the next edge of the control path. -/
theorem guards (L : List P.Triple) (ok : ∀ t ∈ L, Request d β t) :
    ∃ S : Finset P.Name, (∀ z ∈ S, z < d) ∧ ∀ f : P.Name → P.Name,
      (∀ z ∈ S, f z ≤ z) → ∀ t ∈ L, t.2.1 = d → P.Cheaper (act f t.2.2) β := by
  induction L with
  | nil => exact ⟨∅,by simp,by simp⟩
  | cons a L ih =>
    obtain ⟨h,u⟩ := ok a List.mem_cons_self
    obtain ⟨A,v,w⟩ := h.support
    obtain ⟨S,b,g⟩ := ih fun _ e => ok _ (List.mem_cons_of_mem _ e)
    have end_le : a.2.1 ≤ d := u.elim LT.lt.le fun e => e.1.le
    refine ⟨A ∪ S,fun z e => (Finset.mem_union.mp e).elim
      (fun t => (w z t).trans_lt (h.lt.trans_le end_le)) (b z),?_⟩
    intro f m t ht eq
    rcases List.mem_cons.mp ht with rfl|e
    · exact v.left (u.resolve_left eq.not_lt).2 fun _ r => m _ (Finset.mem_union_left _ r)
    exact g f (fun _ r => m _ (Finset.mem_union_right _ r)) _ e eq

noncomputable def send (c d : P.Name) (f : P.Name → P.Name) (t : P.Triple) : P.Triple :=
  (f t.1,dst c d f t.2.1,act f t.2.2)

theorem paths (fair : P.Fair) (ctrl : P.E β c d)
    (S : Finset P.Name) (lt : ∀ a ∈ S, a < d) (L : List P.Triple)
    (ok : ∀ t ∈ L, Request d β t) :
    ∃ f : P.Name → P.Name, StrictMonoOn f S ∧ (∀ a ∈ S, f a < c) ∧
      (∀ a ∈ S, a < c → f a = a) ∧ (∀ a ∈ S, f a ≤ a) ∧
      ∀ t ∈ L, E P (act f t.2.2) (f t.1) (dst c d f t.2.1) := by
  induction ctrl generalizing S L with
  | single h =>
    obtain ⟨f,m,w⟩ := reflect_batch fair h S lt L ok
    exact ⟨f,fun _ a _ b => m _ a _ b,w⟩
  | @tail y z r e ih =>
    obtain ⟨A,small,fee⟩ := guards L ok
    let B := (L.map fun t => t.2.1).toFinset.filter (· < z)
    have low : ∀ a ∈ S ∪ A ∪ B, a < z := by
      intro a ha
      rcases Finset.mem_union.mp ha with h|h
      · exact (Finset.mem_union.mp h).elim (lt _) (small _)
      exact (Finset.mem_filter.mp h).2
    obtain ⟨f,m,sub,fix,left,u⟩ := reflect_batch fair e _ low L ok
    have saved : ∀ a ∈ S, a ∈ S ∪ A ∪ B := fun _ h =>
      Finset.mem_union_left _ (Finset.mem_union_left _ h)
    have aux : ∀ t ∈ L, t.2.1 < z → f t.2.1 < y := by
      intro t ht l
      exact sub _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,rfl⟩),l⟩))
    have next : ∀ t ∈ L.map (send y z f), Request y β t := by
      intro t ht
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
      refine ⟨u _ ha,?_⟩
      change Limit y β (dst y z f a.2.1) (act f a.2.2)
      unfold dst; split
      next q => exact .inr ⟨rfl,fee f (fun _ h => left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ h))) a ha q⟩
      next q => exact .inl (aux _ ha ((ok a ha).2.resolve_right fun k => q k.1))
    obtain ⟨g,gm,gs,gf,gl,gu⟩ := ih (S.image f) (by
      intro t ht
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
      exact sub _ (saved _ ha)) _ next
    have im : ∀ a ∈ S, f a ∈ S.image f := fun _ h => Finset.mem_image_of_mem _ h
    refine ⟨g ∘ f,fun _ i _ j l => gm (im _ i) (im _ j) (m _ (saved _ i) _ (saved _ j) l),
      fun _ i => gs _ (im _ i),?_,fun _ i => (gl _ (im _ i)).trans (left _ (saved _ i)),?_⟩
    · intro a ha l
      have eq := fix _ (saved _ ha) (l.trans (E.lt r))
      exact (gf _ (im _ ha) (eq.trans_lt l)).trans eq
    intro t ht
    have w := gu _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
    change P.E (act (g ∘ f) t.2.2) ((g ∘ f) t.1) (dst c y g (dst y z f t.2.1)) at w
    by_cases l : t.2.1 = z
    · simpa [dst,l] using w
    have le := aux _ ht ((ok _ ht).2.resolve_right fun k => l k.1)
    simpa [dst,l,le.ne] using w

#print axioms paths
end R5KLowerRestart.Route
