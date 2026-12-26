import R5TRJoinedActual
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosedSelect
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRFibres R5TRNeighbors R5TRAssembly
open R5TRJoined (root rootAt rate closed chosen below_iff Bounds)
open R5TRClosed (record)
open R5TRPropagate (event Register)
open R5TRBooks (domainAt)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {q x y u p b : M.R} {s L D t : M.N} {A : M.R}

/-- A predicate of the mother alone, before any slot or child is requested. -/
def Seeded (a : Start f facts) (p : M.R) := ∃ s L D A,
  Log f s L D A ∧ p = mother G s (R.M.atIndex D L) (data G L D A) ∧
  ∃ i, record G s (R.M.atIndex D 0) = root G (G.col (chosen a).choose i)

theorem seededLow (a : Start f facts) : Unary (M:=M) (Seeded a) := by
  intro _ _ _ z
  refine exN ?_
  intro _ _ _ p _ t
  refine exN ?_
  intro _ _ _ q _ l
  refine exN ?_
  intro _ _ _ r _ d
  refine exR ?_
  intro _ _ _ k _ v
  have m' := r.trans k
  have n' := q.trans m'
  have s' := num (n'.num t)
  have l' := num (m'.num l)
  have d' := num (k.num d)
  refine (logLow f s' l' d' (real v)).and (((real ((p.trans n').real z)).eq
    (motherLow G s' (idxLow f d' l') (dataLow G l' d' (real v)))).and (exN ?_))
  intro _ _ _ h _ i
  have col := G.col_def (Real.const (chosen a).choose) (num i)
  exact ((motherLow G s' (idxLow f d' (Local.Num.const 0)) (Real.const (G.numeral G.zero))).comp h).eq
    ((G.col_def (G.col_def col (Local.Num.const G.zero)) (Local.Num.const G.zero)).pair G (Real.const _))

def restrict (a : Start f facts) (S : M.F) := (unary_family G.low
  (P:=fun p => M.upper p S ∧ Seeded a p)
  (fun p => (Simple.elem p (Term.const _)).and (seededLow a p))).choose

theorem restrictAt (a : Start f facts) (S : M.F) (p : M.R) :
    M.upper p (restrict a S) ↔ M.upper p S ∧ Seeded a p :=
  (unary_family G.low (P:=fun p => M.upper p S ∧ Seeded a p)
    (fun p => (Simple.elem p (Term.const _)).and (seededLow a p))).choose_spec p

theorem along (h : Seeded a p) (step : Grow f b p y) : Seeded a y := by
  obtain ⟨s,L,D,A,log,rfl,i,hit⟩ := h
  obtain ⟨_,_,_,_,E,B,e,rfl,pre,t,k,g⟩ := step
  obtain ⟨rfl,_,de⟩ := motherInj e
  obtain ⟨rfl,rfl,rfl⟩ := dataInj de
  refine ⟨_,_,_,_,log.extend pre rfl t k g,rfl,i,?_⟩
  rw [pre.1 0 (R.M.zero _)] at hit
  exact hit

/-- The log in `ClosedPair` and the actual supplying mother end at the
same address. Their closed beginnings are therefore equal. -/
theorem align (facts : Facts M) (loc : Located f q u x) (pair : ClosedPair f x y) :
    ∃ z, ∀ s L D A, Log f s L D A → Rows.mother G (G.col q z) =
      mother G s (R.M.atIndex D L) (data G L D A) → root G y = record G s (R.M.atIndex D 0) := by
  obtain ⟨z,_,_,_,_,_,_,_,_,off,src,lt,_,ex,_⟩ := loc
  obtain ⟨_,_,_,_,_,U,B,ex',_,_,ey,_,tip,K,_,_,_,_,log,src',lt',addr⟩ := pair
  obtain ⟨rfl,e,_⟩ := motherInj (ex.symm.trans ex')
  have same := R5TROldColumn.sameMother facts src lt src' lt' (e.trans addr)
  refine ⟨z,?_⟩
  intro s L D A g mom
  rw [off,name,(Rows.fields _ _ _).2] at mom
  obtain ⟨rfl,endEq,_⟩ := motherInj mom
  have eq := (R5TROldColumn.samePath facts log g (same.symm.trans endEq)).2 0 (R.M.zero _)
  rw [rootAt ey,←tip,eq]

theorem selected (seed : ∀ i, Seeded a (Rows.mother G (G.col q i)))
    (loc : Located f q u x) (pair : ClosedPair f x y) :
    ∃ i, root G y = root G (G.col (chosen a).choose i) := by
  obtain ⟨z,h⟩ := align facts loc pair
  obtain ⟨s,L,D,A,g,e,i,v⟩ := seed z
  exact ⟨i,(h s L D A g e).trans v⟩

variable {n : ℕ} {S : M.F}
theorem ofOffers (r : a.Offers n (restrict a S) q) :
    a.Offers n S q ∧ ∀ i, Seeded a (Rows.mother G (G.col q i)) := by
  refine ⟨⟨?_,r.2⟩,?_⟩
  · intro i
    obtain ⟨p,j,x,h,e⟩ := r.1 i
    exact ⟨p,j,x,⟨((restrictAt a S p).mp h.1).1,h.2⟩,e⟩
  intro i
  obtain ⟨p,j,x,h,e⟩ := r.1 i
  rw [e,(Rows.fields _ _ _).2]
  exact ((restrictAt a S p).mp h.1).2

end
end R5TRClosedSelect
