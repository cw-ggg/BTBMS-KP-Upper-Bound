import R5TRPropagateRoute
import R5TRRank
set_option autoImplicit false
namespace R5TRPropagate
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local R5TRClock
open R5TRTrack R5TRAlignment R5UpperSeeds OneY.PairPTO.ACA
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}
    {m : ℕ} {path : R5TRClock.Path m G} (f : Frame path R)

def Positive (x : M.R) := ∃ i b l d k H, x = Frame.name G i b l d ∧ f.At i b l k H ∧ H ≠ R.zero

theorem positiveLow : Unary (M:=M) (Positive f) := by
  intro _ _ _ a
  refine exN ?_
  intro _ _ _ p _ t
  refine exN ?_
  intro _ _ _ q _ u
  refine exN ?_
  intro _ _ _ r _ v
  refine exR ?_
  intro _ _ _ s _ w
  refine exN ?_
  intro _ _ _ z _ k
  refine exN ?_
  intro _ _ _ y _ h
  have d := z.trans y
  have g := s.trans d
  have e := r.trans g
  have b := q.trans e
  have ii := num (b.num t)
  have bb := num (e.num u)
  have ll := num (g.num v)
  exact ((real ((p.trans b).real a)).eq (Frame.nameLow ii bb ll (real (d.real w)))).and
    ((f.atLow ii bb ll (num (y.num k)) (num h)).and (Simple.eq h (Term.const _)).neg)

theorem survives (facts : Facts M) {x : M.R} (h : Positive f x) :
    f.Survives (Frame.grade G 0) x := by
  obtain ⟨i,b,l,d,k,H,rfl,v,z⟩ := h
  refine ⟨_,_,_,_,_,_,rfl,v,?_⟩
  change ¬M.pred lessIndex (R5TRRank.level.get G.ar.raw H) (G.succ G.zero)
  rw [(R5TRRank.equations facts G H).2 (by unfold Ground.zero; rwa [f.p.zero])]
  apply (G.ar.succ _ _).mpr
  by_contra b
  exact G.ar.zero _ ((G.ar.succ _ _).mp b)

/-- The guard has no effect on any full terminal fibre of an actual book. -/
def target (P : Pools G) : Pools G :=
  ⟨(binary_family G (E:=fun α x => (P.row α).has x ∧ Positive f x)
    (fun a b => (G.edge_def (Term.const _) a b).and (positiveLow f b))).choose,P.relation⟩

theorem targetAt (P : Pools G) (α x : M.R) :
    ((target f P).row α).has x ↔ (P.row α).has x ∧ Positive f x := by
  unfold target Pools.row
  exact (binary_family G (E:=fun α x => (P.row α).has x ∧ Positive f x)
    (fun a b => (G.edge_def (Term.const _) a b).and (positiveLow f b))).choose_spec α x

variable {f}

theorem Table.positive (facts : Facts M) {T : Table G} (h : Table.Book f T)
    {x : M.R} (v : (T.fibres.row (last G)).has x) : Positive f x := by
  rw [h.final.retained,h.final.full] at v
  obtain ⟨p,H,g,_⟩ := Table.read h.toLetters ((h.final.tag _ _ v.1).mp v.2)
  obtain ⟨i,b,d,_,u,e,_⟩ := Table.visible facts h.toLetters v.1.1 g
  exact ⟨i,b,_,d,p,H,u,e,(emptyIff R facts _ _ _ _ g).2 rfl⟩

theorem Table.entire (facts : Facts M) {T : Table G} (h : Table.Book f T)
    {P : Pools G} {α} (e : T.fibres.row (last G) = P.row α) :
    T.fibres.row (last G) = (target f P).row α := by
  rw [e]
  have a : (P.row α).has = ((target f P).row α).has := by
    funext x
    apply propext
    rw [targetAt]
    exact ⟨fun g => ⟨g,Table.positive facts h (by rwa [e])⟩,And.left⟩
  exact congrArg (fun p => Axis.mk p (P.row α).lt) a

end
end R5TRPropagate
