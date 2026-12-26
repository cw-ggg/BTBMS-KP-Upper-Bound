import KPLevels.RankedL

/-! Ranking in a transitive KP set which contains all ambient reals.
The ambient KP model may have nonstandard natural numbers. -/
namespace OrdinalBridge.AdmissibleRank
open GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse
noncomputable section

variable {U W : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}
    {a d r w g : U}

/-- The image of the predicate is an actual set in the larger model. -/
def Visible (T : ℕ → W → W → Prop) (ι : U → W) (P : U → Prop) : Prop :=
  ∃ s, ∀ y, Mem T y s ↔ ∃ x, ι x = y ∧ P x

/-- Every visible nonempty subset with a smaller point below each of its
points gives a graph on the whole inner omega. -/
def Reads (T : ℕ → W → W → Prop) (ι : U → W) (w : U) (D : Chain V) : Prop :=
  ∀ P, Visible T ι P → (∃ x, P x) → (∀ x, P x → D.node x) →
    (∀ x, P x → ∃ y, P y ∧ D.lt y x) → D.Descending w

section Interface
variable [Nonempty U]

theorem rank_or_fall {ι : U → W} (M : KP V) (o : Head.Ord V a)
    (sub : Sub V d a) (e : Linear V d r)
    (vis : Visible T ι e.order.Bad) (read : Reads T ι w e.order) :
    (∃ f, Fall V w d r f) ∨ ∃ b f, Rank V d r b f := by
  by_cases h : ∃ x, e.order.Bad x
  · have step : ∀ x, e.order.Bad x → ∃ y, e.order.Bad y ∧ e.order.lt y x := by
      intro x p
      obtain ⟨y,t,u⟩ := Chain.one_worse M p.1 p.2
      exact ⟨y,⟨(e.order.domain t).1,u⟩,t⟩
    obtain ⟨_,p⟩ := read _ vis h (fun _ t => t.1) step
    exact .inl (Linear.descent M p)
  have bd : e.order.Bounded a := ⟨o,sub⟩
  obtain ⟨b,_,p⟩ := Chain.all_good M bd (fun x m => of_not_not fun u => h ⟨x,m,u⟩)
  exact .inr ⟨b,Linear.ranked M p⟩

/-- In the outer model choose the membership-least available predecessor.
All candidates are ordinals, so no choice or constructibility is needed. -/
theorem iterate_subset (M : KP V) (n : Head.Omega V w) (o : Head.Ord V a)
    (sub : Sub V d a) (non : ∃ x, Mem V x d)
    (step : ∀ x, Mem V x d → ∃ y, Mem V y d ∧ Graph.Entry V r y x) :
    ∃ f, Fall V w d r f := by
  obtain ⟨x,m⟩ := non
  let next := fun u v => Graph.Entry V r v u ∧
    ∀ t, Mem V t v → ¬(Mem V t d ∧ Graph.Entry V r t u)
  have moves : ∀ u, Mem V u d → ∃ v, Mem V v d ∧ next u v := by
    intro u h
    obtain ⟨v,⟨k,t⟩,l⟩ := M.minimal (P:=fun v => Mem V v d ∧ Graph.Entry V r v u)
      (.small (by kp_form)) (step _ h)
    exact ⟨v,k,t,l⟩
  let P : Process V := {
    ok := fun u => Mem V u d
    start := fun u => u=x
    next := next
    initial := ⟨x,m,rfl⟩
    first := fun _ _ _ p _ q => p.trans q.symm
    moves := moves
    unique := by
      intro u v z _ h p k q
      rcases M.compare (PairLex.member_ord o (sub _ h))
          (PairLex.member_ord o (sub _ k)) with l|l|l
      · exact (q.2 _ l ⟨h,p.1⟩).elim
      · exact l
      exact (p.2 _ l ⟨k,q.1⟩).elim
    root := E1.bounded (Def.eq ident (.const _))
    rule := E1.bounded (by unfold next; kp_form)
    check := A1.bounded (Def.mem ident (.const _)) }
  have code := P.positive M (E1.bounded (Def.mem ident (.const d))) w
  obtain ⟨h,k⟩ := M.graph code (P.total M n) (P.single M n)
  obtain ⟨f,c,b⟩ := M.clean w d h
  have spec (i y) : Graph.Entry V f i y ↔ Mem V i w ∧ P.Value w i y := by
    rw [b,k]
    exact ⟨fun p => p.2.2,fun p => ⟨p.1,p.2.ok p.1,p⟩⟩
  refine ⟨f,⟨c,?_⟩,fun _ _ v => ((b _ _).mp v).2.1,?_⟩
  · intro i mi
    obtain ⟨y,q⟩ := P.total M n i mi
    exact ⟨y,(spec _ _).mpr ⟨mi,q⟩,fun _ z => P.single M n mi ((spec _ _).mp z).2 q⟩
  intro i j u v t p q
  obtain ⟨mi,l⟩ := (spec _ _).mp p
  exact (l.step M n mi t ((spec _ _).mp q).2).1

/-- Store the two projections of one internal codec as binary graphs. -/
theorem projections (M : KP V) (C : Codec V w) :
    ∃ l h, ∀ n i j, C.atN n i j ↔ Graph.Entry V l n i ∧ Graph.Entry V h n j := by
  obtain ⟨l,p⟩ := M.relation w w (R:=fun n i => ∃ j, Mem V j w ∧ C.atN n i j)
    (D1.bounded (by kp_form))
  obtain ⟨h,q⟩ := M.relation w w (R:=fun n j => ∃ i, Mem V i w ∧ C.atN n i j)
    (D1.bounded (by kp_form))
  refine ⟨l,h,fun n i j => ?_⟩
  rw [p,q]
  constructor
  · intro t
    obtain ⟨u,v,z⟩ := C.typed t
    exact ⟨⟨u,v,j,z,t⟩,u,z,i,v,t⟩
  rintro ⟨⟨_,_,j',_,t⟩,_,_,i',_,s⟩
  obtain ⟨rfl,rfl⟩ := C.one t s
  exact t

end Interface

/-- Only downward closure for subsets of the specified omega is used. -/
def SharedReals (B : Passage V T) (w : U) : Prop :=
  ∀ b, Sub T b (B.e w) → ∃ c, B.e c = b

section Transfer
variable [Nonempty U] [Nonempty W] {B : Passage V T} {f : W}

/-- Code the outer sequence by the bits of its values' inner names. Both
models use the same two projection graphs, even on nonstandard indices. -/
theorem read_bits (M : KP V) (N : KP T) (shared : SharedReals B w)
    (C : Codec V w) (g : U) (fall : Fall T (B.e w) (B.e d) (B.e r) f) :
    ∃ b, ∀ n i j x, C.atN n i j → Graph.Entry T f (B.e i) (B.e x) →
      (Mem V n b ↔ Graph.Entry V g x j) := by
  obtain ⟨l,h,p⟩ := projections M C
  let bit := fun n => ∃ i, Mem T i (B.e w) ∧ ∃ j, Mem T j (B.e w) ∧
    Graph.Entry T (B.e l) n i ∧ Graph.Entry T (B.e h) n j ∧
    ∃ x, Mem T x (B.e d) ∧ Graph.Entry T f i x ∧ Graph.Entry T (B.e g) x j
  have test : Def T {id} bit := by unfold bit; kp_form
  obtain ⟨u,k⟩ := N.separate (B.e w) test
  obtain ⟨b,rfl⟩ := shared u (fun _ m => ((k _).mp m).1)
  refine ⟨b,fun n i j x t v => (B.mem _ _).trans ((k _).trans ?_)⟩
  obtain ⟨mn,mi,mj⟩ := C.typed t
  constructor
  · rintro ⟨_,i',si,j',sj,pl,ph,y,_,e,s⟩
    obtain ⟨i',rfl⟩ := B.down _ _ si
    obtain ⟨j',rfl⟩ := B.down _ _ sj
    have u := (p n i' j').mpr ⟨(B.entry _ _ _).mpr pl,(B.entry _ _ _).mpr ph⟩
    obtain ⟨rfl,rfl⟩ := C.one t u
    obtain rfl := fall.1.single v e
    exact (B.entry _ _ _).mpr s
  intro s
  obtain ⟨pl,ph⟩ := (p _ _ _).mp t
  exact ⟨(B.mem _ _).mp mn,_,(B.mem _ _).mp mi,_,(B.mem _ _).mp mj,
    (B.entry _ _ _).mp pl,(B.entry _ _ _).mp ph,_,fall.2.1 _ _ v,v,(B.entry _ _ _).mp s⟩

/-- Decode the shared real by bounded binary separation in the inner KP model. -/
theorem descent_of_fall (M : KP V) (N : KP T) (shared : SharedReals B w)
    (n : Head.Omega V w) (names : Names V a w g) (sub : Sub V d a) (e : Linear V d r)
    (fall : Fall T (B.e w) (B.e d) (B.e r) f) : e.order.Descending w := by
  obtain ⟨C⟩ := M.codec n
  obtain ⟨b,bits⟩ := read_bits M N shared C g fall
  let Q := fun i x => ∀ j, Mem V j w → ∀ k, Mem V k w →
    C.atN k i j → (Mem V k b ↔ Graph.Entry V g x j)
  have test : D1 V (up {id} id) (fun z : U × U => Q z.1 z.2) := by
    apply D1.bounded
    unfold Q
    kp_form
  obtain ⟨h,p⟩ := M.relation w d test
  have total (i) (m : Mem V i w) : ∃ x, Graph.Entry T f (B.e i) (B.e x) := by
    obtain ⟨y,v,_⟩ := fall.1.2 _ ((B.mem _ _).mp m)
    obtain ⟨x,rfl⟩ := B.down _ _ (fall.2.1 _ _ v)
    exact ⟨x,v⟩
  have spec (i x) : Graph.Entry V h i x ↔ Graph.Entry T f (B.e i) (B.e x) := by
    rw [p]
    constructor
    · rintro ⟨m,u,q⟩
      obtain ⟨y,t⟩ := total _ m
      have eq : x=y := by
        apply names _ _ (sub _ u) (sub _ ((B.mem _ _).mpr (fall.2.1 _ _ t)))
        intro j l
        obtain ⟨k,z⟩ := C.all m l
        exact (q _ l _ (C.typed z).1 z).symm.trans (bits _ _ _ _ z t)
      exact eq.symm ▸ t
    intro t
    exact ⟨(B.mem _ _).mpr (fall.1.domain t),(B.mem _ _).mpr (fall.2.1 _ _ t),
      fun _ _ _ _ z => bits _ _ _ _ z t⟩
  refine ⟨h,?_,?_,fun _ _ t => ((p _ _).mp t).2.1,?_⟩
  · intro i
    constructor
    · intro m
      obtain ⟨x,t⟩ := total _ m
      exact ⟨x,(spec _ _).mpr t⟩
    rintro ⟨_,t⟩
    exact ((p _ _).mp t).1
  · intro i _ x y t u
    exact B.e.injective (fall.1.single ((spec _ _).mp t) ((spec _ _).mp u))
  intro i j x y s t u
  exact ⟨((p _ _).mp u).2.1,((p _ _).mp t).2.1,(B.entry _ _ _).mpr
    (fall.2.2 _ _ _ _ ((B.succ _ _).mp s) ((spec _ _).mp t) ((spec _ _).mp u))⟩

/-- Absence of an internal descending graph persists in the outer model. -/
theorem no_fall_up (M : KP V) (N : KP T) (shared : SharedReals B w)
    (n : Head.Omega V w) (names : Names V a w g) (sub : Sub V d a) (e : Linear V d r)
    (h : ¬∃ f, Fall V w d r f) : ¬∃ f, Fall T (B.e w) (B.e d) (B.e r) f := by
  rintro ⟨_,p⟩
  obtain ⟨_,q⟩ := descent_of_fall M N shared n names sub e p
  exact h (Linear.descent M q)

/-- Pull back a visible set without a least point by iterating in the outer KP
model and transferring the resulting set graph through one shared real. -/
theorem reads (M : KP V) (N : KP T) (shared : SharedReals B w)
    (n : Head.Omega V w) (n' : Head.Omega T (B.e w)) (o : Head.Ord V a)
    (names : Names V a w g) (sub : Sub V d a) (e : Linear V d r) :
    Reads T B.e w e.order := by
  rintro P ⟨s,hs⟩ ⟨x,m⟩ nodes step
  have incl : Sub T s (B.e d) := by
    intro y h
    obtain ⟨z,rfl,p⟩ := (hs _).mp h
    exact (B.mem _ _).mp (nodes z p)
  have bd : Sub T s (B.e a) := by
    intro y h
    obtain ⟨z,rfl,p⟩ := (hs _).mp h
    exact (B.mem _ _).mp (sub _ (nodes z p))
  have down (y) (h : Mem T y s) : ∃ z, Mem T z s ∧ Graph.Entry T (B.e r) z y := by
    obtain ⟨u,rfl,p⟩ := (hs _).mp h
    obtain ⟨v,k,l⟩ := step _ p
    exact ⟨_,(hs _).mpr ⟨v,rfl,k⟩,(B.entry _ _ _).mp l.2.2⟩
  obtain ⟨f,q⟩ := iterate_subset N n' ((B.ordinal _).mp o) bd
    ⟨_,(hs _).mpr ⟨x,rfl,m⟩⟩ down
  exact descent_of_fall M N shared n names sub e (f:=f)
    ⟨q.1,fun _ _ t => incl _ (q.2.1 _ _ t),q.2.2⟩

end Transfer

section SetModel
variable {c : U} {A G Ω : Inside V c}

/-- Relativization to a set makes the entire inner bad-point test bounded
outside. The separating set is allowed to lie outside the inner model. -/
theorem visible_bad [Nonempty (Inside V c)] (N : KP V) (M : KP (inner V c))
    (D : Chain (inner V c)) : Visible V Subtype.val D.Bad := by
  obtain ⟨q,t,_,σ,h⟩ := induction_slots (Chain.bad_test M D).first
  obtain ⟨s,p⟩ := N.separate c (test_one q σ)
  have eq (x : Inside V c) :
      InFrame V c q (update (fun i => (σ i).val) 0 x.val) ↔ D.Bad x := by
    have k := in_frame q t (update σ 0 x)
    rw [val_update] at k
    exact k.trans (h x)
  refine ⟨s,fun y => (p y).trans ?_⟩
  constructor
  · rintro ⟨m,u⟩
    exact ⟨⟨y,m⟩,rfl,(eq ⟨y,m⟩).mp u⟩
  rintro ⟨x,rfl,u⟩
  exact ⟨x.property,(eq x).mpr u⟩

theorem inner_omega (tr : Head.Trans V c) (n : Head.Omega V Ω.val) :
    Head.Omega (inner V c) Ω :=
  ⟨(Inside.inductive_iff tr Ω).mpr n.1,
    fun x h y => n.2 _ ((Inside.inductive_iff tr x).mp h) y.val⟩

/-- The only closure requirement beyond transitivity and the two KP models
is that every outer subset of omega belongs to the inner set. -/
theorem ranking (N : KP V) (tr : Head.Trans V c) (M : KP (inner V c))
    (n : Head.Omega V Ω.val) (shared : ∀ b, Sub V b Ω.val → Mem V b c)
    (o : Head.Ord (inner V c) A) (names : Names (inner V c) A Ω G) :
    Ranking (inner V c) A Ω := by
  letI : Nonempty U := ⟨c⟩
  letI : Nonempty (Inside V c) := ⟨Ω⟩
  let H : Core V := ⟨N,Ω.val,n⟩
  let B := H.passage tr Ω.property
  have reals : SharedReals B Ω := fun b h => ⟨⟨b,shared b h⟩,rfl⟩
  intro d r sub e
  exact rank_or_fall M o sub e (visible_bad N M e.order)
    (reads M N reals (inner_omega tr n) n o names sub e)

/-- At a given head, KPLevels supplies names below the inner first uncountable. -/
theorem rankedL_at {z : Inside V c} (N : KP V) (tr : Head.Trans V c) (M : KP (inner V c))
    (n : Head.Omega V Ω.val) (shared : ∀ b, Sub V b Ω.val → Mem V b c)
    (vl : Constructible Truth.checks (inner V c)) (q : FirstUncountable (inner V c) A Ω)
    (h : RealLevel (inner V c) A z) :
    Schema.Models (nameHead (inner V c) Ω A z) Schema.RankedL := by
  letI : Nonempty (Inside V c) := ⟨Ω⟩
  have k := inner_omega tr n
  obtain ⟨_,names⟩ := M.w1_names vl k q
  have result := ranking N tr M n shared q.1 names
  let L := nameHead (inner V c) Ω A z
  have marked : Schema.Models L Schema.Marked := Schema.marked_models.mpr
    ⟨M.retag _ _ _,tag_constructible vl _ _ _,Ω,A,z,k,q,h,Schema.Tagged.self _ _ _ _⟩
  rintro p (rfl|m)
  · exact (Schema.rankAll_valid (V:=L) (a:=A) (w:=Ω) (fun _ => Iff.rfl)
      (fun _ => Iff.rfl)).mpr (fun d r u e => result d r u ⟨e.irrefl,e.trans,e.total⟩)
  exact marked p m

/-- The head itself can also be constructed inside. -/
theorem rankedL (N : KP V) (tr : Head.Trans V c) (M : KP (inner V c))
    (n : Head.Omega V Ω.val) (shared : ∀ b, Sub V b Ω.val → Mem V b c)
    (vl : Constructible Truth.checks (inner V c)) (q : FirstUncountable (inner V c) A Ω) :
    ∃ z, Schema.Models (nameHead (inner V c) Ω A z) Schema.RankedL := by
  letI : Nonempty (Inside V c) := ⟨Ω⟩
  obtain ⟨z,h⟩ := M.realLevel_exists vl q.1
  exact ⟨z,rankedL_at N tr M n shared vl q h⟩

end SetModel

#print axioms rank_or_fall
#print axioms iterate_subset
#print axioms read_bits
#print axioms descent_of_fall
#print axioms no_fall_up
#print axioms reads
#print axioms visible_bad
#print axioms ranking
#print axioms rankedL_at
#print axioms rankedL

end
end OrdinalBridge.AdmissibleRank
