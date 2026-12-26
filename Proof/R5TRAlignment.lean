import R5TRAlignmentSeed

/-! The remaining conditions concern the actual physical tables and their propagation. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TRAlignment
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section

variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}

namespace Frame
variable [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R)

/-- Check each offered position, leaving its literal colour and mother data intact. -/
def Certified (n : ℕ) (T : Rows G) := ∀ u, T.Offer u → ∃ i a j, f.Source n u i a j

def Keep (n : ℕ) (T : Rows G) (p x : M.R) :=
  G.edge T.slots p x ∧ ∃ i a j, f.Source n (G.pair x p) i a j

theorem keepLow (n : ℕ) (T : Rows G) : Binary (M:=M) (f.Keep n T) := by
  intro X Γ p x a b
  refine (G.edge_def (Term.const _) a b).and (exN ?_)
  intro _ _ _ q _ u
  refine exN ?_
  intro _ _ _ r _ v
  refine exN ?_
  intro _ _ _ d _ w
  exact f.sourceLow n (((real b).pair G (real a)).comp (q.trans (r.trans d)))
    (num ((r.trans d).num u)) (num (d.num v)) (num w)

def rows (n : ℕ) (T : Rows G) : Rows G :=
  ⟨T.selected,(binary_family G (f.keepLow n T)).choose,T.cmp⟩

theorem rowsAt (n : ℕ) (T : Rows G) (p : M.R) (l : M.N) (x : M.R) :
    (f.rows n T).At p l x ↔ T.At p l x ∧
      ∃ i a j, f.Source n (G.pair x (G.pair p (G.numeral l))) i a j := by
  unfold Rows.At rows
  rw [(binary_family G (f.keepLow n T)).choose_spec]
  exact and_assoc.symm

theorem certified (n : ℕ) (T : Rows G) : f.Certified n (f.rows n T) := by
  rintro _ ⟨p,l,x,h,rfl⟩
  exact ((f.rowsAt n T _ _ _).mp h).2

theorem retainSlot {n : ℕ} {T : Rows G} {s a j k H : M.N} {d x : M.R}
    (h : T.At (mother G s a d) j x) (v : f.At s a j k H)
    (e : (readings path).level H = grade G n) : (f.rows n T).At (mother G s a d) j x :=
  (f.rowsAt n T _ _ _).mpr ⟨h,_,_,_,⟨x,d,rfl⟩,_,_,v,e⟩

theorem finite (n : ℕ) {T : Rows G} (h : T.FiniteRows) : (f.rows n T).FiniteRows := by
  have sub (p j x) (e : (f.rows n T).At p j x) := ((f.rowsAt n T p j x).mp e).1
  have inc (x) (e : (f.rows n T).colors.has x) : T.colors.has x := by
    obtain ⟨p,j,a⟩ := e
    exact ⟨p,j,sub _ _ _ a⟩
  refine ⟨?_,fun p j x y a b => h.unique _ _ _ _ (sub p j x a) (sub p j y b),
    ⟨fun x a => h.linear.irrefl x (inc x a),
     fun x y z a b c => h.linear.trans x y z (inc x a) (inc y b) (inc z c),
     fun x y a b => h.linear.tri x y (inc x a) (inc y b)⟩⟩
  intro p
  obtain ⟨b,t⟩ := h.bound p
  exact ⟨b,fun j x e => t _ _ (sub p j x e)⟩

/-- Locating a position requires no rank comparison or rank reader. -/
def Hit (u t : M.R) := ∃ s a j b l d e x, u = G.pair x (name G s a j d) ∧
  t = name G s b l e ∧ InHeight R (R.pair a j) b ∧ f.Points s b l a

theorem hitEdge {T : Rows G} {n : ℕ} (c : f.Certified n T) {u t : M.R}
    (offer : T.Offer u) (h : f.Hit u t) : G.edge (f.returns n) u t := by
  obtain ⟨i,a,j,v⟩ := c u offer
  obtain ⟨x,d,rfl⟩ := v.1
  obtain ⟨s,b,k,r,l,d',e,y,q,rfl,w,z⟩ := h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := nameInj (G.pair_eq q).2
  exact (f.returns_iff _ _ _).mpr ⟨_,_,_,_,_,v,w,z,_,rfl⟩

theorem hitRecord (facts : Facts M) (t : Record f.p) {i j l : M.N}
    (lt : i < t.last) (h : InHeight R (R.pair (t.addr i) j) (t.addr (R.M.S i)))
    (p : f.Points t.time t.tip l (t.addr i)) (d e x : M.R) :
    f.Hit (G.pair x (name G t.time (t.addr i) j d)) (name G t.time t.tip l e) :=
  ⟨_,_,_,_,_,_,_,_,rfl,rfl,t.range facts ((R.M.next _ _).mpr lt) h,p⟩

def Survives (g : M.N) (t : M.R) := ∃ i b l d k J, t = name G i b l d ∧
    f.At i b l k J ∧ ¬ M.pred lessIndex ((readings path).level J) g

theorem entrance {g : M.N} {t : M.R} (h : f.Survives g t) :
    ∃ y, G.edge f.residual t (G.numeral y) ∧ ¬ M.pred lessIndex y g := by
  obtain ⟨_,_,_,d,_,_,rfl,e,v⟩ := h
  exact ⟨_,(f.residualAt e d _).mpr rfl,v⟩

theorem remaining (facts : Facts M) {g : M.N} {t : M.R} (h : f.Survives g t) :
    ∃ i a, ¬ M.pred lessIndex ((readings path).level ((readings path).height i a)) g := by
  obtain ⟨i,b,l,_,_,_,_,e,v⟩ := h
  exact ⟨i,addr R b l,by rw [f.actual facts e]; exact v⟩

structure Physical (n : ℕ) (T : Rows G) where
  bottom : Pools G
  target : Pools G
  retained : M.F
  sources : f.Certified n T
  readback : ∀ q, T.Request q → bottom.bad q
  late : ∀ q, T.Request q → ∃ α, G.edge retained q α
  routes : ∀ q α, T.Request q → G.edge retained q α →
    Nonempty (R5TRClock.Route G (bottom.row q) (target.row α))
  locate : ∀ q α t, T.Request q → G.edge retained q α → (target.row α).has t →
    ∃ j, f.Hit (G.col q j) t
  entrance : ∀ α t, (target.row α).has t → f.Survives (grade G n) t

def layer (facts : Facts M) {n : ℕ} {T : Rows G} (p : f.Physical n T) :
    Layer (readings path) n T where
  bottom := p.bottom
  target := p.target
  retained := p.retained
  returns := f.returns n
  residual := f.residual
  readback := p.readback
  late := p.late
  routes := p.routes
  locate := by
    intro q α t r e h
    obtain ⟨j,u⟩ := p.locate q α t r e h
    exact ⟨j,f.hitEdge p.sources (r.1.1 j) u⟩
  entrance := fun α t h => f.entrance (p.entrance α t h)
  aligned := f.aligned facts T n

/-- The plan, its base and its terminal propagation are not supplied by the
numeric argument. Their duties are confined to stages actually reached. -/
structure Construction where
  plan : Plan G
  base : Stage G
  last : Stage G → LastRows G
  names : Paid plan.names
  initial : Paid base.colors
  step : ∀ n, n < m-1 → ∀ s, plan.Done base n s → Paid s.colors →
    (plan.rows n s).FiniteRows ∧ Nonempty (f.Physical n (plan.rows n s)) ∧
    Lower (M:=M) (plan.rule n s)
  finish : ∀ s, plan.Done base (m-1) s → Paid s.colors → LastLaws (readings path) m (last s)

def interpretation (a : f.Construction) : Interpretation path :=
  ⟨readings path,rfl,a.plan,a.base,a.last⟩

theorem laws (facts : Facts M) (a : f.Construction) : Laws (f.interpretation a) where
  cap := cap path facts
  falls := falls path facts
  names := a.names
  initial := a.initial
  step := by
    intro n h s d b
    obtain ⟨v,⟨p⟩,r⟩ := a.step n h s d b
    exact ⟨v,⟨f.layer facts p⟩,r⟩
  finish := a.finish

end Frame

theorem frame (facts : Facts M) (a : R5TRClock.Path m G) :
    ∃ (_ : LinearOrder M.N) (_ : Zero M.N) (B : RawModel M.pred), Nonempty (Frame a B) := by
  obtain ⟨o,z,B,p,u,e⟩ := track a facts
  exact ⟨o,z,B,⟨⟨p,u,e⟩⟩⟩

theorem perSeed (build : ∀ m, 2 ≤ m → ∀ (M : Model) (G : Ground M),
    RealClock.Scheme G → HasW G → Facts M → ∀ a : R5TRClock.Path m G,
    ∀ [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame a R),
      Nonempty f.Construction) : PerSeed := by
  apply R5TRClock.conditionalPerSeed
  intro m h M G sch w facts a
  obtain ⟨_,_,B,⟨f⟩⟩ := frame facts a
  obtain ⟨c⟩ := build m h M G sch w facts a f
  exact ⟨f.interpretation c,f.laws facts c⟩

end
end R5TRAlignment
