import R5TRClockFusion

/-! Specialization of Passage. Only previously named cuts are used.
The numerical readers are parameters so the rank and track proofs can
be developed with independent imports. -/
set_option autoImplicit false
namespace R5TRClock
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local R5AdmissibleDomain
open OneY.PairPTO.ACA (lessIndex)
noncomputable section
variable {M : Model} {G : Ground M} {T : Rows G}

/-- A single retained label along old cuts, including the entrance. -/
structure Route (G : Ground M) (start finish : Axis M) where
  cuts : Axis M
  tie : Axis M
  fibres : Pools G
  clocks : Paid cuts ∧ Paid tie
  support : Fusion.Support tie cuts fibres
  pairs : Fusion.Pairs tie cuts fibres
  first : ∀ s, cuts.has s → (¬∃ j, cuts.has j ∧ cuts.lt j s) → fibres.row s = start
  last : ∃ s, cuts.has s ∧ fibres.row s = finish

theorem Route.carry {start finish : Axis M} (p : Route G start finish) (b : Bad G start) :
    Bad G finish := by
  obtain ⟨s,t,e⟩ := p.last
  have top := Fusion.propagate p.tie p.cuts p.fibres p.clocks.2 p.clocks.1 p.support p.pairs
    (fun j h r => by unfold Pools.bad; rw [p.first j h r]; exact b) s t
  obtain ⟨q,m,_⟩ := top
  rw [←e]
  exact ⟨q,m.1⟩

/-- Bound's return clause on the very same trajectory. Address a
points to an attachment, while r is relative to its entire height. -/
structure Readings (G : Ground M) where
  state : M.N → M.N
  down : M.N → M.N
  level : M.N → M.N
  label : M.N → M.N
  host : M.N → M.N

namespace Readings
variable (v : Readings G)

def height (i a : M.N) := v.down (G.pack (v.state i) a)

def Falls := ∀ i a r, let H := v.height i a
  v.label (G.pack H r) = v.host a →
    M.pred lessIndex (v.level (v.down (G.pack H r))) (v.level H)

open OmegaY.PTO.Sentence (num) in
theorem fromGrades (m : ℕ) (g : ∀ i a, let H := v.height i a
    ∃ d ≤ m - 1, v.level H = num G.ar.raw d ∧
      ∀ r, v.label (G.pack H r) = v.host a →
        ∃ k < d, v.level (v.down (G.pack H r)) = num G.ar.raw k) : v.Falls := by
  have mono (d k : ℕ) (l : k < d) : M.pred lessIndex (num G.ar.raw k) (num G.ar.raw d) := by
    induction d with
    | zero => exact (Nat.not_lt_zero _ l).elim
    | succ d ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp l with h|rfl
      · exact G.ar.linear.trans _ _ _ (ih h) (G.ar.lt_succ _)
      exact G.ar.lt_succ _
  intro i a r H e
  obtain ⟨d,_,b,t⟩ := g i a
  obtain ⟨k,l,w⟩ := t r e
  exact (show M.pred lessIndex (v.level (v.down (G.pack (v.height i a) r)))
    (v.level (v.height i a)) from by rw [w,b]; exact mono d k l)

/-- Link the parent code, the grade of the actual offering, and the
residual grade to readings in the same source and height. -/
def Aligned (T : Rows G) (returns residual : M.F) (grade : M.N) :=
  ∀ u t j, T.Offer u → G.edge returns u t → G.edge residual t (G.numeral j) →
    ∃ i a r, let H := v.height i a
      v.label (G.pack H r) = v.host a ∧ v.level H = grade ∧
        v.level (v.down (G.pack H r)) = j

theorem strict {returns residual : M.F} {grade : M.N} (f : v.Falls)
    (l : v.Aligned T returns residual grade) {u t j} (h : T.Offer u)
    (a : G.edge returns u t) (b : G.edge residual t (G.numeral j)) : M.pred lessIndex j grade := by
  obtain ⟨i,x,r,e,p,q⟩ := l _ _ _ h a b
  rw [←p,←q]
  exact f i x r e
end Readings

def passage (grade : M.N) (bottom target : Pools G) (retained returns residual : M.F)
    (readback : ∀ q, T.Request q → bottom.bad q)
    (late : ∀ q, T.Request q → ∃ α, G.edge retained q α)
    (routes : ∀ q α, T.Request q → G.edge retained q α →
      Nonempty (Route G (bottom.row q) (target.row α)))
    (locate : ∀ q α t, T.Request q → G.edge retained q α → (target.row α).has t →
      ∃ i, G.edge returns (G.col q i) t)
    (entrance : ∀ α t, (target.row α).has t →
      ∃ j, G.edge residual t (G.numeral j) ∧ ¬ M.pred lessIndex j grade)
    (v : Readings G) (f : v.Falls) (aligned : v.Aligned T returns residual grade) : Passage T where
  grade := grade
  bottom := bottom
  target := target
  retained := retained
  returns := returns
  residual := residual
  readback := readback
  late := late
  transfer := fun q α h l => (Classical.choice (routes q α h l)).carry
  locate := locate
  entrance := entrance
  strict := fun _ _ _ => v.strict f aligned

end
end R5TRClock
