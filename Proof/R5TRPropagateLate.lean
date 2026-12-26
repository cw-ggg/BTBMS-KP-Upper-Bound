import R5TRPropagateFair
import R5TRPropagateRoute
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TRPropagate
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local R5TRClock R5AdmissibleDomain
open OmegaY.PTO.Gap.SetTree (Term pair_inj)
noncomputable section
variable {M : Model} {G : Ground M} (W : Window G)

def Numeric (M : Model) (x : M.N → M.R) :=
  ∀ {X : Type} {Γ : Ctx M X} {i}, Local.Num Γ i → Real Γ (fun v => x (i v))

/-- Avoid the entire weak initial interval at each coordinate. Every name
is compared by the W-least representative of a real projection. -/
theorem Window.repeatAbove {x : M.N → M.R} (l : Numeric M x) (q : M.R) :
    ∃ token, ∀ i, W.signs.lt (x i) (G.pair q token) := by
  let P := fun i y => W.Miss (x i) i y ∧ ∀ z, W.Miss (x i) i z → ¬W.signs.lt z y
  have least (i) : ∃! y, P i y := by
    obtain ⟨F,d⟩ := unary_family G.low (P:=W.Miss (x i) i)
      (fun t => W.missLow (Real.const _) (Local.Num.const _) (real t))
    obtain ⟨y,u⟩ := W.missing (x i) i
    obtain ⟨b,_,c,m⟩ := W.well.wf F ⟨y,rfl,(d y).mpr u⟩
    refine ⟨b,⟨(d b).mp c,fun z e r => m z rfl r ((d z).mpr e)⟩,?_⟩
    rintro a ⟨g,t⟩
    rcases W.well.order.tri a b rfl rfl with r|r|r
    · exact (m _ rfl r ((d _).mpr g)).elim
    · exact r
    exact (t _ ((d _).mp c) r).elim
  obtain ⟨token,d⟩ := G.of_bits (P:=fun i j => ∃ y, P i y ∧ M.lower j y) (by
    intro _ _ _ _ a b
    refine exR ?_
    intro _ _ _ r _ t
    have k := num (r.num a)
    refine ((W.missLow (l k) k (real t)).and (allR ?_)).and (Simple.mem (r.num b) t)
    intro _ _ _ u _ s
    exact (W.missLow (l (k.comp u)) (k.comp u) (real s)).imp (W.well.low.lt s (u.real t)).neg)
  refine ⟨token,fun i => ?_⟩
  obtain ⟨y,e,t⟩ := least i
  have eq : G.col token i = y := by
    refine M.real_ext fun j => (d i j).trans ⟨?_,fun h => ⟨y,e,h⟩⟩
    rintro ⟨z,v,h⟩; exact (t z v) ▸ h
  have right : G.col (G.pair q token) G.one = token :=
    M.real_ext fun j => (G.col_mem _ _ j).trans (G.right _ _ _)
  exact Classical.byContradiction fun r => e.1 _ r (by rwa [right])

/-- History reads use the entire mother code, with a designated default
for unused positions. Only the actual history needs to include the selected label. -/
structure Register (G : Ground M) where
  cuts : Axis M
  endCut : M.R
  choices : M.F
  history : M.R → M.N → M.R
  low : ∀ {X : Type} {Γ : Ctx M X} {m i}, Real Γ m → Local.Num Γ i →
    Real Γ (fun z => history (m z) (i z))

namespace Register
variable (J : Register G)

def atCut (s m b : M.R) := G.edge J.choices s (G.pair m b)

def mom (G : Ground M) (q : M.R) (i : M.N) := Rows.mother G (G.col q i)

theorem momLow {X : Type} {Γ : Ctx M X} {q : X → M.R} {i : X → M.N}
    (a : Real Γ q) (b : Local.Num Γ i) : Real Γ (fun z => mom G (q z) (i z)) :=
  G.col_def (G.col_def (G.col_def a b) (Local.Num.const _)) (Local.Num.const _)

def Above (q α : M.R) := ∀ i j, W.signs.lt (J.history (mom G q i) j) α

theorem above (q : M.R) : ∃ tok, J.Above W q (G.pair q tok) := by
  let x := fun k => J.history (mom G q (G.ar.raw.left k)) (G.ar.raw.right k)
  have l : Numeric M x := by
    intro X Γ i a
    constructor
    intro Y Δ π r y t
    have d : Simple Δ (fun z => ∃ u v, G.pack u v = i (π z) ∧ J.history (mom G q u) v = y z) := by
      refine exN ?_
      intro _ _ _ c _ b
      refine exN ?_
      intro _ _ _ w _ j
      have k := num (w.num b)
      exact ((k.pair G (num j)).eq (a.comp (r.trans (c.trans w)))).and
        ((J.low (momLow (Real.const _) k) (num j)).eq (real ((c.trans w).real t)))
    refine d.congr fun z => ⟨?_,fun g => ⟨_,_,G.ar.raw.pair_unpair _,g⟩⟩
    rintro ⟨u,v,e,h⟩
    unfold x
    rw [←e,Ground.pack,G.ar.raw.left_pair,G.ar.raw.right_pair]; exact h
  obtain ⟨tok,t⟩ := W.repeatAbove l q
  refine ⟨tok,fun i j => ?_⟩
  simpa only [x,G.ar.raw.left_pair,G.ar.raw.right_pair] using t (G.ar.raw.pair i j)

end Register
end
end R5TRPropagate
