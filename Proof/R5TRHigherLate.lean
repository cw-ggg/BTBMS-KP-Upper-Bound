import R5TRHigherEnd
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRHigher
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres
noncomputable section
variable {M : Model} {G : Ground M}

variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {f : Frame path R} {B : Table G} {C : Run G} {n : ℕ}
  {D : Frozen G} {A E : Axis M} {s t x y b : M.R}
variable {W : Window G} {F S cmp rel : M.F} {facts : Facts M} {q tok : M.R}
open OmegaY.PTO.Gap.SetTree (Term)

def Bounded (W : Window G) (F : M.F) (f : Frame path R) (β : M.R) :=
  ∀ y, G.edge F β y → ∀ k b, Ref f y k b → (axis W).has b ∧ (b = β ∨ (axis W).lt b β)

theorem boundLow : Unary (M:=M) (Bounded W F f) := by
  intro _ _ _ β
  refine allR ?_
  intro _ _ _ r _ y
  refine (G.edge_def (Term.const _) (r.real β) y).imp (allN ?_)
  intro _ _ _ p _ k
  refine allR ?_
  intro _ _ _ u _ b
  have t := (r.trans (p.trans u)).real β
  exact (refLow f (real ((p.trans u).real y)) (num (u.num k)) (real b)).imp
    (((axisPaid W).low.has b).and ((Simple.eqR b t).or ((axisPaid W).low.lt b t)))

/-- Every frozen entry is bounded by *each* actual write of this mother.
The induction runs on the paid registration axis, not the physical length. -/
theorem bounded (chart : Chart G (axis W) (Update f) F) :
    ∀ β, (axis W).has β → Bounded W F f β := by
  apply (axisPaid W).wf.simple G.low (boundLow (W:=W) (f:=f) (F:=F) (realId M))
  intro β h ih y v k b r
  obtain ⟨_,parent,⟨s,L,U,Y,V,Z,rfl,rfl,pre,tag,_,_⟩,old⟩ := (chartAt chart h).mp v
  obtain ⟨_,_,_,_,j,eq,_,l,rfl,e⟩ := r
  obtain ⟨rfl,_,d⟩ := motherInj eq
  obtain ⟨rfl,rfl,rfl⟩ := dataInj d
  rcases R.M.lt_next_iff.mp l |>.eq_or_lt with rfl|a
  · exact ⟨e ▸ (tag.symm ▸ h),.inl (e.symm.trans tag)⟩
  rcases old with ⟨⟨_,_,_,_,z⟩,_⟩|⟨γ,w,g,lt⟩
  · have zero := (dataInj (motherInj z).2.2).1
    rw [zero,show G.zero = 0 from f.p.zero.trans R.z] at a
    exact (not_lt.mpr (R.M.zero j) a).elim
  have prev : Ref f (mother G s (R.M.atIndex U L) (data G L U Y))
      (R.S (R5TRTrack.program R5TRTrack.pr_number R (R.M.atIndex U j))) b :=
    ⟨_,_,_,_,j,rfl,unpack f parent,a,rfl,(pre.2 _ a).trans e⟩
  obtain ⟨b',rfl|d⟩ := ih _ g lt _ w _ _ prev
  · exact ⟨b',.inr lt⟩
  exact ⟨b',.inr ((axisPaid W).order.trans _ _ _ b' g h d lt)⟩

/-- A chosen label is either the absent parent, or an actual reference in
that static record. The comparison of genuine names uses the same order. -/
structure Roster (W : Window G) (f : Frame path R) (B : Table G) (C : Run G) (S : M.F) : Prop where
  atEnd : C.axis.has C.top
  here : C.axis.has C.init
  top : ∀ s, C.axis.has s → s = C.top ∨ C.axis.lt s C.top
  chosen : ∀ p, M.upper p S ↔ ∃ j, G.edge C.selected C.top (G.pair p (G.numeral j))
  previous : ∀ x, G.edge C.selected C.top x → C.X B C.top x
  start : ∀ x, G.edge C.selected C.init x → G.edge B.selected (last G) x
  ref : ∀ x k b j H, M.upper x B.domain → B.head R x j k H → B.nameAt x k b → Ref f (G.col x G.zero) k b
  compare : ∀ b, (axis W).has b → (axis W).lt b B.α → B.names.lt b B.α
  signs : ∀ s x, C.axis.has s → G.edge C.selected s x →
    ∃ b, G.edge (C.labels s) x b ∧ B.tag R x (C.cut s x) b

def Eligible (B : Table G) (C : Run G) (q : M.R) := ∀ i, ∃ j,
  let x := G.pair (Rows.mother G (G.col q i)) (G.numeral j)
  (∀ s, (old G).has s → G.edge B.selected s x ∧ ∃ b, G.edge (B.labels s) x b ∧ B.names.lt b B.α) ∧
  (∀ s, C.axis.has s → G.edge C.selected s x ∧ ∃ b, G.edge (C.labels s) x b ∧ B.names.lt b B.α)

theorem eligible (chart : Chart G (axis W) (Update f) F) (a : Fields W F f facts B (G.pair q tok))
    (o : Roster W f B C S) (r : Presentation (D.rows f n S) q) (u : G.edge (tokens W F) q tok) :
    Eligible B C q := by
  intro i
  have sel : M.upper (Rows.mother G (G.col q i)) S := by
    obtain ⟨p,j,x,v,e⟩ := r.1 i
    rw [e,(Rows.fields _ _ _).2]; exact v.1
  obtain ⟨j,m⟩ := (o.chosen _).mp sel
  let x := G.pair (Rows.mother G (G.col q i)) (G.numeral j)
  have inX := o.previous _ m
  have low {l b} (tag : B.tag R x l b) : B.names.lt b B.α := by
    rcases tag with ⟨_,rfl⟩|⟨k,H,t,v⟩
    · exact a.book.least _ a.book.named (Ne.symm a.book.genuine)
    have ref := o.ref _ _ _ _ _ inX.1.1 t v
    have eq : G.col x G.zero = Rows.mother G (G.col q i) :=
      M.real_ext fun _ => (G.col_mem _ _ _).trans (G.left _ _ _)
    rw [eq] at ref
    obtain ⟨β,⟨g,w⟩,z⟩ := ((tokenAt W F q tok).mp u).1 i
    obtain ⟨d,e⟩ := bounded chart _ g _ w _ _ ref
    apply o.compare b d
    rw [a.sign]
    rcases e with rfl|e
    · exact z
    exact (axisPaid W).order.trans _ _ _ d g (stamped W _) e z
  have new (s) (hs : C.axis.has s) : G.edge C.selected s x := by
    rcases o.top _ hs with rfl|l
    · exact m
    exact inX.2 _ hs l
  refine ⟨j,?_,?_⟩
  · intro s hs
    have get {l} (v : B.Sheet R s l) (w : G.edge B.selected s x) :
        G.edge B.selected s x ∧ ∃ b, G.edge (B.labels s) x b ∧ B.names.lt b B.α := by
      have h := v.selected _ w
      obtain ⟨b,_,z⟩ := v.total _ h
      exact ⟨w,b,z,low ((v.tag _ _ h).mp z)⟩
    rcases R5TRPropagate.view G hs with rfl|⟨k,l,rfl⟩
    · exact get a.book.final (o.start _ (new _ o.here))
    exact get (a.book.finite _ _) (inX.1.2 _ hs (prior G _ _))
  intro s hs
  obtain ⟨b,v,t⟩ := o.signs _ _ hs (new _ hs)
  exact ⟨new _ hs,b,v,low t⟩
end
end R5TRHigher
