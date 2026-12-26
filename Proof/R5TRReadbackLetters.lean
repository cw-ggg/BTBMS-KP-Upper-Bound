import R5TRAlignment

/-! Letters are comparison keys. Their realizations are occurrence records,
which need not be unique, even within one class. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TRReadback
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local R5AdmissibleDomain R5TRClock
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M}

/-- The class index distinguishes the type of head and the frozen name. -/
structure Letters (G : Ground M) where
  alphabet : Axis M
  defined : alphabet.Defined
  linear : Linear M alphabet.has alphabet.lt
  classes : Axis M
  paid : Paid classes
  records : M.F
  cover : ∀ x, alphabet.has x → ∃ a t, classes.has a ∧ G.edge records x (G.pair a t)
  monotone : ∀ x y a b t u, alphabet.has x → alphabet.has y →
    G.edge records x (G.pair a t) → G.edge records y (G.pair b u) →
    alphabet.lt x y → classes.lt a b ∨ a = b

namespace Letters
variable (L : Letters G)

def Rep (x a t : M.R) := L.alphabet.has x ∧ G.edge L.records x (G.pair a t)

def Used (a t : M.R) := ∃ x, L.Rep x a t

def Preserves (a : M.R) (P : Axis M) := ∀ x y t u,
  L.Rep x a t → L.Rep y a u → L.alphabet.lt x y → P.lt t u

/-- A named graph reads a finite weakly decreasing child list from an offer. -/
structure Lists (T : Rows G) (q : M.R) where
  graph : M.F
  total : ∀ i, ∃ v, G.edge graph (G.col q i) v
  valid : ∀ i v, G.edge graph (G.col q i) v → (words G L.alphabet).has v
  first : ∀ i j v u, G.edge graph (G.col q i) v → G.edge graph (G.col q j) u →
    T.colors.lt (Rows.key G (G.col q i)) (Rows.key G (G.col q j)) →
    ∃ k, Words.wins G (sum G (point G) L.alphabet) v u k

/-- Minimum in the image of the very same q, without an external sequence
of chosen decompositions or a clock for the new colours. -/
theorem failure {T : Rows G} {q : M.R} (r : T.Request q) (D : L.Lists T q) :
    ¬ InternalWF M L.alphabet.has L.alphabet.lt := by
  intro h
  have p := wordsPaid G L.alphabet ⟨L.defined,L.linear,h⟩
  obtain ⟨F,d⟩ := unary_family G.low (P:=fun v => ∃ i, G.edge D.graph (G.col q i) v) (by
    intro X Γ v a
    exact exN fun _ k _ b => (G.col_def (Real.const q) (num b)).edge G
      (real (k.real a)) (Term.const _))
  obtain ⟨v,c⟩ := D.total G.zero
  obtain ⟨u,_,e,minimal⟩ := p.wf F ⟨v,D.valid _ _ c,(d _).mpr ⟨_,c⟩⟩
  obtain ⟨i,b⟩ := (d _).mp e
  obtain ⟨y,f⟩ := D.total (G.succ i)
  exact minimal y (D.valid _ _ f) (D.first _ _ _ _ f b (r.1.2 i)) ((d _).mpr ⟨_,f⟩)

/-- Project the counterexample family onto records in one least class. -/
theorem concentrate (h : ¬ InternalWF M L.alphabet.has L.alphabet.lt) :
    ∃ a, L.classes.has a ∧ ∃ D : M.F, (∃ t, M.upper t D) ∧
      (∀ t, M.upper t D → L.Used a t) ∧
      ∀ P, L.Preserves a P → ∀ t, M.upper t D → ∃ u, M.upper u D ∧ P.lt u t := by
  unfold InternalWF at h
  obtain ⟨F,f⟩ := not_forall.mp h
  obtain ⟨⟨x,hx,fx⟩,none⟩ := Classical.not_imp.mp f
  let A (a t : M.R) := ∃ y, L.Rep y a t ∧ M.upper y F
  have low : Binary (M:=M) A := by
    intro X Γ a t i j
    refine exR ?_
    intro Y Δ π k y b
    exact ((L.defined.has b).and ((real b).edge G ((real (k.real i)).pair G
      (real (k.real j))) (Term.const _))).and (Simple.elem b (Term.const _))
  obtain ⟨C,c⟩ := unary_family G.low (P:=fun a => ∃ t, A a t)
    (fun i => exR fun _ k _ b => low (k.real i) b)
  obtain ⟨b,u,hb,lu⟩ := L.cover x hx
  obtain ⟨a,ha,m,minimal⟩ := L.paid.wf C ⟨b,hb,(c _).mpr ⟨u,x,⟨hx,lu⟩,fx⟩⟩
  obtain ⟨D,d⟩ := unary_family G.low (P:=A a) (fun j => low (Term.const _) j)
  obtain ⟨t,ht⟩ := (c _).mp m
  refine ⟨a,ha,D,⟨t,(d _).mpr ht⟩,?_,?_⟩
  · intro v hv
    obtain ⟨y,k,_⟩ := (d _).mp hv
    exact ⟨y,k⟩
  intro P cmp v hv
  obtain ⟨y,r,fy⟩ := (d _).mp hv
  have down : ∃ z, L.alphabet.has z ∧ L.alphabet.lt z y ∧ M.upper z F := by
    by_contra e
    exact none ⟨y,r.1,fy,fun z g l w => e ⟨z,g,l,w⟩⟩
  obtain ⟨z,g,l,w⟩ := down
  obtain ⟨s,o,k,e⟩ := L.cover z g
  rcases L.monotone _ _ _ _ _ _ g r.1 e r.2 l with lt|eq
  · exact (minimal s k lt ((c _).mpr ⟨o,z,⟨g,e⟩,w⟩)).elim
  subst s
  exact ⟨o,(d _).mpr ⟨z,⟨g,e⟩,w⟩,cmp _ _ _ _ ⟨g,e⟩ r l⟩

/-- Keep all terms in the projected family, even if the full pool is larger. -/
theorem lift (w : HasW G) {a : M.R} {D : M.F}
    (ne : ∃ t, M.upper t D) (use : ∀ t, M.upper t D → L.Used a t)
    {P : Axis M} (d : P.Defined) (inc : ∀ t, L.Used a t → P.has t)
    (down : ∀ t, M.upper t D → ∃ u, M.upper u D ∧ P.lt u t) :
    ∃ v, Stream G P.has P.lt v ∧ ∀ i, L.Used a (G.col v i) := by
  obtain ⟨E,I,k,o⟩ := w
  have sel : Selection M (fun u => M.upper u I) (G.edge E) :=
    ⟨o.2.2.2,fun {_ _} => o.2.2.1 _ _,fun h g => G.edge_def (Term.const _) h g⟩
  obtain ⟨t,b⟩ := ne
  obtain ⟨v,s⟩ := stream_of_failure G sel (P:=fun y => M.upper y D)
    (fun i => Simple.elem i (Term.const _)) d.lt (fun y _ => k y) (F:=D) ⟨t,b,b⟩ (by
      rintro ⟨z,h,_,m⟩
      obtain ⟨u,c,r⟩ := down z h
      exact m u c r c)
  exact ⟨v,⟨fun i => inc _ (use _ (s.1 i)),s.2⟩,fun i => use _ (s.1 i)⟩

def Earlier (a : M.R) := ∃ P : Axis M, P.Defined ∧ L.Preserves a P ∧
  ∀ t, L.Used a t → GoodAt G P t

theorem extract (w : HasW G) {T : Rows G} {q : M.R} (r : T.Request q) (D : L.Lists T q)
    (P : Axis M) (d : P.Defined) (fresh : M.R → Prop)
    (split : ∀ a, L.classes.has a → L.Earlier a ∨
      fresh a ∧ L.Preserves a P ∧ ∀ t, L.Used a t → P.has t) :
    ∃ v, Stream G P.has P.lt v ∧ ∃ a, fresh a ∧ ∀ i, L.Used a (G.col v i) := by
  obtain ⟨a,ha,F,ne,use,down⟩ := L.concentrate (L.failure r D)
  rcases split a ha with ⟨B,db,lt,good⟩|⟨f,lt,inc⟩
  · obtain ⟨v,s,g⟩ := L.lift w ne use db (fun y b => (good y b).1) (down B lt)
    exact ((good _ (g G.zero)).2 ⟨v,s,rfl⟩).elim
  obtain ⟨v,s,g⟩ := L.lift w ne use d inc (down P lt)
  exact ⟨v,s,a,f,g⟩
end Letters
end
end R5TRReadback
