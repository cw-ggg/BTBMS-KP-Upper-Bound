import R5AdmissibleSemanticsModel

/-! 对明确给定的外部有限推导理论 R 加入全实数良序存在句。
按 ThreeSort.Arithmetic 的同程序约定给出非严格上界。 -/
namespace R5AdmissibleSemantics
open GapStudy GapStudy.Separation GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open GapStudy.GapNext.Weak.Syntax (tagGuard tags)

def hasOrder : Full := .neg (.and (.low tagGuard) (.neg
  (Full.exF (Full.exF (.and (.low (.all .real (.elem 0 0))) RealClock.Syntax.clock)))))

def withOrder : Set Formula := insert (Tagged.statement hasOrder) RealClock.R

variable {M : ThreeSort.Model} (B : Local.Ground M)

theorem hasOrder_eval (ρ : ThreeSort.Env M) : hasOrder.eval ρ ↔
    (ρ.n 0=B.zero → ρ.n 1=B.one → ∃W I, (∀x, M.upper x I) ∧ RealClock.Clock B I W) := by
  simp only [hasOrder,Full.eval,tags B,not_and,not_not,and_imp]
  refine imp_congr_right fun u => imp_congr_right fun v => ?_
  rw [Full.exF_eval]
  refine exists_congr fun W => ?_
  rw [Full.exF_eval]
  refine exists_congr fun I => and_congr Iff.rfl ?_
  exact RealClock.Syntax.clock_eval B ((ρ.top W).top I) u v

theorem hasOrder_iff : (∀ ρ : ThreeSort.Env M, hasOrder.eval ρ) ↔
    ∃W I, (∀x, M.upper x I) ∧ RealClock.Clock B I W := by
  constructor
  · intro h
    obtain ⟨r⟩ := M.real
    obtain ⟨u⟩ := M.fam
    let ρ : ThreeSort.Env M := ⟨cons (fun _ => B.one) B.zero,fun _ => r,fun _ => u⟩
    exact (hasOrder_eval B ρ).mp (h ρ) rfl rfl
  exact fun h ρ => (hasOrder_eval B ρ).mpr fun _ _ => h

variable {U : Type} {V : Relation U} [Nonempty U] (C : Scene V)

theorem order_holds (L : Constructible Truth.checks V) {Q : Declared.Order}
    (h : derives withOrder Q) : Bare.Holds C.H Q := by
  obtain ⟨W,w⟩ := designated C L
  have pr : Valid (Tagged.assign C.model) (fun _ => True) (Arithmetic.wo Q) := by
    apply OneY.PairPTO.ACA.Second.sound h (base_back (M:=C.model) C.numeric)
    rintro q (rfl|t|⟨s,rfl⟩)
    · refine (Tagged.statement_back C.model _).mpr fun ρ => ?_
      exact (hasOrder_eval C.ground ρ).mpr fun _ _ => ⟨W,allR C,fun x => x.property,w⟩
    · exact T_back (zero_iff.mpr C.low) q t
    exact (Tagged.statement_back C.model _).mpr ((RealClock.Syntax.all_iff C.ground).mpr C.scheme s)
  obtain ⟨lin,min⟩ := (WO_iff C.numeric Q).mp ((lift_back C.model _).mp pr)
  have e := (min_iff C.numeric Q).mp min
  rw [C.all_reals] at e
  exact ⟨lin,e⟩

theorem order_ranked {Q : Declared.Order} (h : derives withOrder Q) : Bare.proves Schema.RankedL Q := by
  apply (Bare.proof_iff (fun _ m => Schema.ranked_pure m) Q).mpr
  intro Y _ T t
  obtain ⟨C⟩ := Schema.scene t
  have L := ((Schema.marked_models (V:=T)).mp (fun _ m => t _ (.inr m))).2.1
  exact (Bare.valid_wo _ _).mpr (order_holds C L h)

theorem order_delta {Q : Declared.Order} (h : derives withOrder Q) : Bare.proves Schema.DeltaK Q :=
  Schema.ranked_to_delta (order_ranked h)

theorem order_upper : Fragments.size convention withOrder ≤ Bare.pto Schema.DeltaK :=
  Fragments.upper convention fun _ h => Bare.otp_le (order_delta h)

theorem order_ranked_upper : Fragments.size convention withOrder ≤ Bare.pto Schema.RankedL :=
  Fragments.upper convention fun _ h => Bare.otp_le (order_ranked h)

theorem order_lower : Fragments.size convention RealClock.R ≤ Fragments.size convention withOrder := by
  have inc : RealClock.R ⊆ withOrder := fun _ m => .inr m
  exact Fragments.upper convention fun _ h => Fragments.instance_le convention (Derives.mono h inc)

end R5AdmissibleSemantics
