import R5TRFibresFirst
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRFibres
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback
noncomputable section
open R5TRPropagate R5WCode
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {G : Ground M} (W : Window G) (F : M.F)
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} (f : Frame path R) (facts : Facts M)

def finish (live cmp : M.F) : Pools G :=
  ⟨(binary_family G (E:=fun α x => G.edge live α x ∧
      ((fullTarget f (axisPaid W) F (grade G 0) cmp).row α).has x)
    (fun a b => (G.edge_def (Term.const _) a b).and (G.edge_def (Term.const _) a b))).choose,cmp⟩

theorem finishAt (live cmp : M.F) (α x : M.R) :
    ((finish W F f live cmp).row α).has x ↔ G.edge live α x ∧
      ((fullTarget f (axisPaid W) F (grade G 0) cmp).row α).has x :=
  (binary_family G (E:=fun α x => G.edge live α x ∧
      ((fullTarget f (axisPaid W) F (grade G 0) cmp).row α).has x)
    (fun a b => (G.edge_def (Term.const _) a b).and (G.edge_def (Term.const _) a b))).choose_spec _ _

variable {W F f facts} {B : Table G} {α x q tok : M.R}

theorem firstPositive (facts : Facts M) {s b r k H : M.N}
    (col : program pr_column R (R.pair (f.p.stateAt s) b) = R.S r)
    (v : f.At s b (limit R r) k H) : First f (grade G 0) s b (limit R r) := by
  have act := (slot_of_column R facts col _).symm.trans v
  have z := (emptyIff R facts _ _ _ _ act).2 rfl
  refine ⟨⟨k,H,v,?_⟩,?_⟩
  · change ¬ M.pred lessIndex (R5TRRank.level.get G.ar.raw H) (G.succ G.zero)
    rw [(R5TRRank.equations facts G H).2 (by unfold Ground.zero; rwa [f.p.zero])]
    apply (G.ar.succ _ _).mpr
    by_contra e
    exact G.ar.zero _ ((G.ar.succ _ _).mp e)
  rintro j l ⟨p,J,t,u⟩
  rw [R.less] at l
  have e := (emptyIff R facts _ _ _ _ ((slot_of_column R facts col _).symm.trans t)).1 l
  have r' : J = G.zero := e.trans f.p.zero.symm
  apply u
  change M.pred lessIndex (R5TRRank.level.get G.ar.raw J) (G.succ G.zero)
  rw [(R5TRRank.equations facts G J).1 r']
  exact G.ar.lt_succ _

theorem Fields.lastTag (d : Fields W F f facts B α) (c : Chart G (axis W) (Update f) F)
    (h : M.upper x B.domain) (cmp : M.F) :
    B.tag R x (B.pos R none x) B.α ↔
      ((fullTarget f (axisPaid W) F (grade G 0) cmp).row α).has x := by
  obtain ⟨s,b,e,ex,col⟩ := d.book.source x h
  have mx : G.col x G.zero = mother G s b e :=
    (congrArg (fun t => G.col t G.zero) ex).trans (aliasMother G _ _ _ _)
  have w := d.writes x h
  rw [mx] at w
  obtain ⟨β,u,y⟩ := w
  obtain ⟨_,L,U,A,z,eq⟩ := chartRegistered c u y
  obtain ⟨rfl,rfl,rfl⟩ := motherInj eq
  have align (k) := d.query x k h
  simp only [mx] at align
  rw [fullAt (axisPaid W) c]
  constructor
  · intro t
    obtain ⟨k,H,v,r⟩ := Table.read d.book.toLetters t
    have a : f.At s (R.M.atIndex U L) (limit R (B.columns x)) k H :=
      (slot_of_column R facts col _).trans v
    exact ⟨s,L,U,A,_,⟨β,u,y⟩,firstPositive facts col a,
      (label W f facts z a).mp ((align k).mp r),ex⟩
  rintro ⟨s',L',U',A',l,_,_,r,v⟩
  obtain ⟨rfl,_,jl,ad⟩ := nameInj (ex.symm.trans v)
  obtain ⟨rfl,rfl,rfl⟩ := dataInj ad
  subst l
  obtain ⟨i,H,li,tag,a⟩ := r
  exact .inr ⟨_,H,(slot_of_column R facts col _).symm.trans a,
    (align _).mpr ((label W f facts z a).mpr ⟨i,H,li,tag,a⟩)⟩

/-- The table's preselection bit is read before looking up a sign.
The second field only records how the two comparison graphs are indexed. -/
structure Cuts (W : Window G) (F : M.F) (f : Frame path R) (facts : Facts M)
    (B : Table G) (q tok : M.R) (cmp live rel : M.F) : Prop
    extends Fields W F f facts B (G.pair q tok) where
  active : ∀ x, B.X (last G) x ↔ G.edge live (G.pair q tok) x
  startCmp : ∀ x y, B.lt x (B.pos R (some G.zero) x) y (B.pos R (some G.zero) y) ↔
    G.edge cmp q (G.pair x y)
  endCmp : ∀ x y, B.lt x (B.pos R none x) y (B.pos R none y) ↔
    G.edge rel (G.pair q tok) (G.pair x y)

omit [LinearOrder M.N] [Zero M.N] in
theorem axisEq {A E : Axis M} (m : ∀ x, A.has x ↔ E.has x) (l : ∀ x y, A.lt x y ↔ E.lt x y) :
    A = E := by
  have a : A.has = E.has := funext fun i => propext (m i)
  have b : A.lt = E.lt := funext fun i => funext fun j => propext (l i j)
  rw [←show Axis.mk A.has A.lt = A from rfl,a,b]

variable {cmp live rel : M.F}

theorem Cuts.start (d : Cuts W F f facts B q tok cmp live rel) (w : HasW G)
    (c : Chart G (axis W) (Update f) F) (u : G.edge (tokens W F) q tok) :
    B.fibres.row (event G G.zero false) = (bottom W F f cmp).row q := by
  refine axisEq (d.firstMem w c u cmp) ?_
  intro x y
  have a := d.book.finite G.zero false
  rw [a.retained,a.cmp]
  exact d.startCmp x y

theorem Cuts.stop (d : Cuts W F f facts B q tok cmp live rel)
    (c : Chart G (axis W) (Update f) F) :
    B.fibres.row (last G) = (finish W F f live rel).row (G.pair q tok) := by
  have a := d.book.final
  rw [a.retained]
  apply axisEq
  · intro x
    rw [a.full,finishAt,←d.active]
    exact and_congr_right fun k => (a.tag _ _ k).trans (d.lastTag c k.1 rel)
  intro x y
  rw [a.cmp]
  exact d.endCmp x y

/-- For the first grade, a single Book already rules out a bottom bad
sequence on the presented q. No shared terminal comparison is needed. -/
theorem Fields.reject (d : Fields W F f facts B (G.pair q tok)) (w : HasW G)
    (c : Chart G (axis W) (Update f) F) {D : Frozen G}
    (r : ∀ i, (T f D (axisPaid W) F 0).Offer (G.col q i))
    (bad : B.fibres.bad (event G G.zero false)) : False := by
  obtain ⟨u,v⟩ := Table.carry facts w d.book rfl rfl bad
  have t := v.1 G.zero
  have a := d.book.final
  rw [a.retained,a.full] at t
  exact noSameGrade D facts c r tok _ F ((d.lastTag c t.1.1 F).mp ((a.tag _ _ t.1).mp t.2))

end
end R5TRFibres
