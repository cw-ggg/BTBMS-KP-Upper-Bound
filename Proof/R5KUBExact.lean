import R5KUBTransfer

/-! 任意标准程序上的精确内外比较，允许程序停机域不全。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace R5KUB
open OneY.PairPTO OneY.PairPTO.ACA Calibration Geo Second R5KFullRoute Ordinal
open OmegaY.PTO.Gap Thin Reduct GapStudy.Separation
open scoped Classical

variable {U : Type} {V : Relation U} {H : HeadData V} {k : ℕ}

theorem target (s : Small (standard k)) :
    ∃ b, PrimrecRel (standard b) ∧ (∀ {U : Type} {V : Relation U} (H : HeadData V),
      Scene V H → Claim H b) ∧ ∃ f : ℕ → ℕ, ∀ i j, standard k i j → standard b (f i) (f j) := by
  obtain ⟨z,h,q,l,d⟩ := s
  obtain ⟨Q,t,rfl⟩ := R5KFairOrdinary.source_iff.mpr h
  let B := R5KClosure.whole Q.full
  letI := B.wo
  have v : Q.otp < B.otp := Q.bound.trans_lt
    ((epsilonAbove_lt _).trans_le (R5KClosure.dominates Q.full))
  choose f e using fun i => typein_surj B.lt ((l i).trans v)
  refine ⟨indexOf B.index,?_,?_,f,?_⟩
  · rw [standard_order]; exact R5KClosure.sum_pr Q.full
  · intro X W J m
    letI : Nonempty X := ⟨J.omega⟩
    exact R5KClosure.arithmetic Q t.1 m.1 J m.2
  rw [standard_order]
  exact fun i j r => (typein_lt_typein _).mp (((e i).trans_lt (d i j r)).trans_eq (e j).symm)

theorem Universal.read (m : Universal H) (k : ℕ) : Claim H k ↔ Small (standard k) := by
  refine ⟨fun h => small_of_not_tall fun t => m.2 k t h,fun l => ?_⟩
  obtain ⟨b,p,u,f,d⟩ := target l
  obtain ⟨i,e⟩ := standard_names (Extend k b) (effective k p).computablePred.to_re
  letI : Nonempty U := ⟨H.omega⟩
  obtain ⟨_,g⟩ := Bare.named H
  letI : Nonempty (Num V) := g.frame.sorts.num
  exact transfer m.1.2 e (m.2 i (e.symm ▸ maps_tall d)) (u H m.1)

theorem Universal.relation (m : Universal H) (k : ℕ) :
    (∃ P, Reals V P ∧ Descent.Path (Eliminate.relation H) (Eliminate.relation H k) P) ↔
    Tall (standard k) := by
  letI : Nonempty U := ⟨H.omega⟩
  obtain ⟨_,g⟩ := Bare.named H
  letI : Nonempty (Num V) := g.frame.sorts.num
  have q := Bare.Reglue.arithmetic H
  obtain ⟨P,_⟩ := q.existsSet
  let ρ := fun _ : ℕ => Classical.arbitrary (Num V)
  let η := fun _ : ℕ => P
  have e : Descent.restrict (Eliminate.relation H) none k = Eliminate.relation H k := by
    funext x y; simp [Descent.restrict,Descent.inside]
  have u := Descent.noDesc_real q k (ρ:=ρ) (η:=η)
  rw [Descent.noDesc,Formula.Real,Descent.descending_real,e] at u
  exact not_iff_not.mp (u.trans ((m.read k).trans small_iff))

theorem Universal.full (m : Universal H) (T : Presentation) : Claim H (indexOf T.index) ↔ T.otp < κ := by
  rw [m.read,standard_order]
  exact small_order T.wo

theorem exact_model : ∃ (U : Type) (V : Relation U) (H : HeadData V),
    Schema.Models V Schema.KNamed ∧ Scene V H ∧ (∀ k, Claim H k ↔ Small (standard k)) ∧
    ∀ T : Presentation, Claim H (indexOf T.index) ↔ T.otp < κ := by
  obtain ⟨U,V,H,m⟩ := universal
  letI : Nonempty U := ⟨H.omega⟩
  exact ⟨U,V,H,Schema.marked_named m.1.1,m.1,m.read,m.full⟩

end R5KUB
