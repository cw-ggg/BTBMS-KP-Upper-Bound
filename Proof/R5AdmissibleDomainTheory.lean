import KPLevels.RealTheory
import Recode.Equivalence

/-! A tagged formulation of §2. The added sentence witnesses a well-order
on all reals. The recursion scheme itself is the real-subdomain version. -/
set_option autoImplicit false
namespace R5AdmissibleDomain
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open GapStudy.GapNext.Weak.Syntax (tagGuard tags)
open OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration OmegaY.PTO.Gap

/-- Two family binders, first the relation and then its full domain. -/
def realOrder : Full :=
  .neg (.and (.low tagGuard) (.neg (.exF (.exF
    (.and (.low (.all .real (.elem 0 0))) RealClock.Syntax.clock)))))

def S : Set Formula := RealClock.R ∪ {Tagged.statement realOrder}

noncomputable def sizeS := Fragments.size convention S

theorem low : Tagged.T 0 ⊆ S := RealClock.low.trans Set.subset_union_left

def HasW {M : Model} (G : Local.Ground M) : Prop :=
  ∃ E I : M.F, (∀ x, M.upper x I) ∧ RealClock.Clock G I E

theorem order_eval {M : Model} (G : Local.Ground M) :
    (∀ ρ : Env M, realOrder.eval ρ) ↔ HasW G := by
  have atTags (ρ : Env M) (u : ρ.n 0 = G.zero) (v : ρ.n 1 = G.one) :
      realOrder.eval ρ ↔ HasW G := by
    simp only [realOrder, Full.eval, tags G, u, v, and_self, true_and, not_not, Full.exF_eval]
    refine exists_congr fun E => exists_congr fun I => and_congr Iff.rfl ?_
    exact RealClock.Syntax.clock_eval G ((ρ.top E).top I) u v
  constructor
  · intro h
    obtain ⟨r⟩ := M.real
    obtain ⟨f⟩ := M.fam
    let ρ : Env M := ⟨cons (fun _ => G.one) G.zero,fun _ => r,fun _ => f⟩
    exact (atTags ρ rfl rfl).mp (h ρ)
  · intro w ρ
    by_cases t : tagGuard.eval ρ
    · obtain ⟨u,v⟩ := (tags G ρ).mp t
      exact (atTags ρ u v).mpr w
    · exact fun h => t h.1

/-- All environments are allowed, in particular all family parameters. -/
theorem validates {M : Model} (G : Local.Ground M) (sch : RealClock.Scheme G) (w : HasW G) :
    ∀ p ∈ S, Valid (Tagged.assign M) (fun _ => True) p := by
  rintro p ((h|⟨q,rfl⟩)|rfl)
  · exact T_back (zero_iff.mpr G.low) _ h
  · exact (Tagged.statement_back M _).mpr ((RealClock.Syntax.all_iff G).mpr sch q)
  · exact (Tagged.statement_back M _).mpr ((order_eval G).mpr w)

theorem semantics (p : Full) :
    Derives (calculus base woAll) S (Tagged.statement p) ↔
      ∀ (M : Model) (G : Local.Ground M), RealClock.Scheme G → HasW G → ∀ ρ : Env M, p.eval ρ := by
  constructor
  · intro h M G sch w
    exact (Tagged.statement_back M _).mp (sound h (base_back (M := M) G.ar.model)
      (validates G sch w))
  intro h
  apply OneY.PairPTO.ACA.Second.complete
  intro U _ V D ne b g
  obtain ⟨s,c⟩ := (Tagged.T_models (d := 0) ne).mp (fun a d => g a (low d))
  obtain ⟨G⟩ := Local.ground ((base_iff s ne).mp b) c
  have sch := (RealClock.Syntax.all_iff G).mp fun q =>
    (Tagged.statement_iff s ne _).mp (g _ (.inl (.inr ⟨q,rfl⟩)))
  have w := (order_eval G).mp ((Tagged.statement_iff s ne _).mp (g _ (.inr rfl)))
  exact (Tagged.statement_iff s ne p).mpr (h _ G sch w)

theorem derives_iff (q : Declared.Order) : derives S q ↔
    ∀ (M : Model) (G : Local.Ground M), RealClock.Scheme G → HasW G → WO M q := by
  let p := Descent.declaredWO q.dom q.rel
  refine (semantics (.low (embed p id id))).trans ?_
  exact forall_congr' fun M => forall_congr' fun G => forall_congr' fun _ =>
    forall_congr' fun _ => (low_iff M p).trans (WO_iff G.ar.model q)

end R5AdmissibleDomain
