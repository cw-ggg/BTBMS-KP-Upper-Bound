import R5AdmissibleDomainTheory

/-! The external full standard structure. No internal truth predicate or
nonstandard proof check is used here. -/
set_option autoImplicit false
namespace R5AdmissibleDomain
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration OmegaY.PTO.Gap

variable (G : Local.Ground ordinary)

private def family (R : ordinary.R → ordinary.R → Prop) : ordinary.F :=
  fun z => ∃ x y, G.pair x y = z ∧ R x y

private theorem family_iff (R : ordinary.R → ordinary.R → Prop) (x y : ordinary.R) :
    G.edge (family G R) x y ↔ R x y := by
  constructor
  · rintro ⟨a,b,e,h⟩
    obtain ⟨rfl,rfl⟩ := G.pair_eq e
    exact h
  · exact fun h => ⟨x,y,rfl,h⟩

theorem ordinary_W : HasW G := by
  let R : ordinary.R → ordinary.R → Prop := WellOrderingRel
  let E := family G R
  have eq : G.edge E = R := funext fun x => funext fun y => propext (family_iff G R x y)
  refine ⟨E,fun _ => True,fun _ => trivial,?_⟩
  unfold RealClock.Clock
  rw [eq]
  letI : IsWellOrder ordinary.R R := WellOrderingRel.isWellOrder
  refine ⟨fun x _ => irrefl x,fun _ _ _ _ _ _ => _root_.trans,
    fun i j _ _ => trichotomous_of R i j,?_⟩
  intro Z ne
  obtain ⟨x,h,l⟩ := (IsWellFounded.wf (r := R)).has_min {y | Z y}
    (by obtain ⟨y,_,a⟩ := ne; exact ⟨y,a⟩)
  exact ⟨x,trivial,h,fun y _ t s => l y s t⟩

private def restrict (I E : ordinary.F) (x y : ordinary.R) := I x ∧ I y ∧ G.edge E x y

private theorem clock_wf {I E : ordinary.F} (c : RealClock.Clock G I E) :
    WellFounded (restrict G I E) := by
  have good : ∀ x, I x → Acc (restrict G I E) x := by
    intro x h
    by_contra hn
    obtain ⟨y,hy,bad,minimal⟩ := c.2.2.2 (fun t => ¬Acc (restrict G I E) t) ⟨x,h,hn⟩
    exact bad (.intro _ fun z e => not_not.mp (minimal z e.1 e.2.2))
  exact ⟨fun x => .intro _ fun y h => good y h.1⟩

theorem ordinary_scheme : RealClock.Scheme G := by
  intro I E c p ρ
  let r := restrict G I E
  let history (i : ordinary.R) (prev : ∀ j, r j i → ordinary.F) : ordinary.F :=
    fun z => ∃ j, ∃ h : r j i, ∃ x, G.pair j x = z ∧ prev j h x
  let next (i : ordinary.R) (prev : ∀ j, r j i → ordinary.F) : ordinary.F :=
    fun x => p.eval (RealClock.input ρ i x (history i prev))
  let wf := clock_wf G c
  let row : ordinary.R → ordinary.F := wf.fix (C := fun _ => ordinary.F) next
  let F := family G row
  refine ⟨F,?_⟩
  intro i hi
  refine ⟨history i (fun j _ => row j),?_,?_⟩
  · intro z
    constructor
    · rintro ⟨j,h,x,e,a⟩
      exact ⟨⟨j,x,e,a⟩,j,h.1,h.2.2,x,e⟩
    · rintro ⟨t,j,hj,e,x,rfl⟩
      exact ⟨j,⟨hj,hi,e⟩,x,rfl,(family_iff G row j x).mp t⟩
  · intro x
    have e : row i = next i (fun j _ => row j) := wf.fix_eq (C := fun _ => ordinary.F) next i
    exact (family_iff G row i x).trans (Iff.of_eq (congrFun e x))

theorem standard_valid : ∀ p ∈ S, Valid (Tagged.assign ordinary) (fun _ => True) p := by
  obtain ⟨g⟩ := Local.ground all_arithmetic (d := 0) (fun k p _ => all_ca k p.full)
  exact validates g (ordinary_scheme g) (ordinary_W g)

/-- This is the sentence before packing a proof of external well-ordering. -/
def Proves (d : Option ℕ) (r : ℕ) : Prop :=
  Derives (calculus base woAll) S (liftFormula (Descent.declaredWO d r))

/-- Analogue of `ThreeSort.Arithmetic.wo_sound` for the tagged theory with W. -/
theorem sound_wo {d : Option ℕ} {r : ℕ} (p : Proves d r) :
    IsWellOrder {n // Descent.inside standard d n} (fun x y => standard r x.val y.val) := by
  have v := (lift_back ordinary _).mp (sound p (base_back all_arithmetic) standard_valid)
  have h : ModelOf paBase standard (Reals ordinary) := all_arithmetic
  obtain ⟨lin,ind⟩ := (Descent.declared_real h _ _).mp
    (v (fun _ => 0) (fun _ _ => False) (fun _ => all_reals _))
  refine {trichotomous := lin.trichotomous, wf := ⟨?_⟩}
  let R := fun x y : {n // Descent.inside standard d n} => standard r x.val y.val
  let P := fun n => ∀ u : Descent.inside standard d n, Acc R ⟨n,u⟩
  have a : ∀ n, Descent.inside standard d n → P n := by
    apply ind P (all_reals P)
    intro n _ prior i
    exact Acc.intro _ fun y e => prior y.val y.property e y.property
  exact fun x => a x.val x.property x.property

end R5AdmissibleDomain
