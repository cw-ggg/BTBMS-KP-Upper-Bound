import R5KPriceRanksLocal
set_option autoImplicit false
noncomputable section
namespace R5KPriceRanks
open R5KFullRoute R5KLowerRestart Ordinal OmegaY.PTO Gap
open OneY.PairPTO OneY.PairPTO.Calibration
attribute [local instance] priceOrder
variable {Q P : Declared.Order} {o : OrderD} {n : ℕ}

/-- One may choose different valid prices even for the same request.
Every selected price must handle every subsequent earlier request. -/
def Adaptive (Q : Declared.Order) := ∃ R : Row Q → OpenPrice → Prop,
    (∀ x, ∃ p, R x p) ∧ ∀ x p, R x p → ∀ y, Prior Q y x → ∃ q, q < p ∧ R y q

theorem adaptive_iff : Adaptive Q ↔ Single Q := by
  constructor
  · rintro ⟨R,m,s⟩
    choose f good least using fun x => (wellFounded_lt (α:=OpenPrice)).has_min {p | R x p} (m x)
    refine ⟨fun x => (f x).val,fun x => (f x).property,?_⟩
    intro y x l
    obtain ⟨q,k,h⟩ := s x _ (good x) y l
    exact (not_lt.mp (least y _ h)).trans_lt k
  rintro ⟨f,h,m⟩
  refine ⟨fun x p => p.val = f x,fun x => ⟨⟨_,h x⟩,rfl⟩,?_⟩
  rintro x ⟨p,u⟩ e y l
  exact ⟨⟨_,h y⟩,(m l).trans_eq e.symm,rfl⟩

def Skip (Q : Declared.Order) (n : ℕ) := ∃ P, SourceTree P ∧ P.rel = Q.rel ∧
  (∀ x, inside P x → inside Q x) ∧ Adaptive P ∧
    ∃ S : Finset (Row Q), S.card ≤ n ∧ ∀ x : Row Q, x ∉ S → inside P x.val

theorem Skip.bound (h : Skip Q n) : Q.otp ≤ capacity + n := by
  obtain ⟨P,_,e,_,a,S,l,t⟩ := h
  exact (remove e S t).trans (add_le_add (single_iff.mp (adaptive_iff.mp a)) (Nat.cast_le.mpr l))

theorem skip_iff (p : provable Q) : Skip Q n ↔ Q.otp ≤ capacity + n := by
  letI := Q.wo
  refine ⟨Skip.bound,fun l => ?_⟩
  by_cases h : Q.otp ≤ capacity
  · exact ⟨Q,source p,rfl,fun _ => id,adaptive_iff.mpr (single_iff.mpr h),∅,by simp,
      fun x _ => x.property⟩
  obtain ⟨x,e⟩ := typein_surj (Prior Q) (not_le.mp h)
  obtain ⟨P,u,r,k,w⟩ := R5KFairBoundary.cut p x
  refine ⟨P,source r,u,fun i a => ((w i).mp a).1,
    adaptive_iff.mpr (single_iff.mpr (k.trans e).le),?_⟩
  let S := {y : Row Q | capacity ≤ rank Q y}
  let f (y : Row Q) := rank Q y - capacity
  have maps : Set.MapsTo f S ↑((Finset.range n).image (fun i : ℕ => (i : Ordinal.{0}))) := by
    intro y m
    have b : f y < n := by
      apply (isNormal_add_right capacity).strictMono.lt_iff_lt.mp
      change capacity + (rank Q y - capacity) < _
      rw [Ordinal.add_sub_cancel_of_le m]
      exact (typein_lt_type _ _).trans_le l
    obtain ⟨i,a⟩ := lt_omega0.mp (b.trans (natCast_lt_omega0 _))
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (Nat.cast_lt.mp (a ▸ b)),a.symm⟩
  have inj : Set.InjOn f S := by
    intro y m z v b
    apply (typein_inj (Prior Q)).mp
    exact (Ordinal.add_sub_cancel_of_le m).symm.trans
      ((congrArg (capacity + ·) b).trans (Ordinal.add_sub_cancel_of_le v))
  have fin := Set.Finite.of_injOn maps inj (Finset.finite_toSet _)
  refine ⟨fin.toFinset,?_,?_⟩
  · rw [← fin.coe_toFinset] at maps inj
    exact (Finset.card_le_card_of_injOn _ maps inj).trans
      (Finset.card_image_le.trans (Finset.card_range n).le)
  intro y a
  have t : rank Q y < capacity := not_le.mp fun m => a ((Set.Finite.mem_toFinset fin).mpr m)
  exact (w _).mpr ⟨y.property,(typein_lt_typein (Prior Q)).mp (t.trans_eq e.symm)⟩

theorem skip_finite (p : provable Q) : (∃ n, Skip Q n) ↔ Q.otp < capacity + omega0 := by
  rw [Ordinal.lt_add_iff omega0_pos.ne']
  constructor
  · rintro ⟨n,h⟩; exact ⟨_,natCast_lt_omega0 n,h.bound⟩
  rintro ⟨b,l,h⟩
  obtain ⟨n,rfl⟩ := lt_omega0.mp l
  exact ⟨n,(skip_iff p).mpr h⟩

theorem exhausted (l : OneY.PairPTO.alpha ≤ Q.otp) :
    (¬∃ f : Row Q → R5KLowerRestart.Price, ∀ {x y}, Prior Q x y → f x < f y) ∧ ¬∃ n, Skip Q n := by
  letI := Q.wo
  constructor
  · rintro ⟨f,m⟩
    exact all_lt.not_ge (l.trans (RelEmbedding.ofMonotone (r:=Prior Q) (s:=(· < ·)) f
      (fun _ _ v => m v)).ordinal_type_le)
  rintro ⟨n,h⟩
  exact (R5KIndexedHost.addLt cap_lt ((natCast_lt_omega0 n).trans R5KIndexedHost.omegaLt)).not_ge
    (l.trans h.bound)

structure Family (P : Declared.Order) : Prop where
  tree : SourceTree P
  high : Order.succ omegaType < P.otp
  cuts : ∀ x ≤ Order.succ omegaType, ∃ Q, Slice P Q ∧ Q.otp = x ∧ Handles Q ∧
    (Adaptive Q ↔ x ≤ capacity) ∧ ((∃ n, Skip Q n) ↔ x < capacity + omega0)

theorem family (p : provable P) (h : Order.succ omegaType < P.otp) : Family P := by
  refine ⟨source p,h,?_⟩
  intro x l
  obtain ⟨Q,s,e⟩ := slice p (l.trans_lt h)
  exact ⟨Q,s,e,through (e.le.trans l),adaptive_iff.trans (single_iff.trans (by rw [e])),
    (skip_finite s.2.1.1).trans (by rw [e])⟩

theorem host : ∃ A : Presentation, NoSearch A.index ∧ Family (Declared.ofFull A) := by
  obtain ⟨B,b,p,h⟩ := R5KStrictFinal.witness
  obtain ⟨A,a,r,k⟩ := R5KStrictAudit.extend b p
  exact ⟨A,a,family r (((Order.succ_le_iff.mpr h).trans_lt k).trans_eq
    (R5KStrictAudit.full_eq A).symm)⟩

theorem barrier (p : Family P) :
    (∃ Q, Slice P Q ∧ Q.otp = capacity ∧ Single Q ∧
      Nonempty (Prior Q ≃r ((· < ·) : OpenPrice → OpenPrice → Prop))) ∧
    (∃ Q, Slice P Q ∧ Q.otp = Order.succ capacity ∧ Handles Q ∧ ¬Adaptive Q ∧
      ∀ T, Slice Q T → Single T) ∧
    (∃ Q, Slice P Q ∧ Q.otp = capacity + omega0 ∧ Handles Q ∧ ¬∃ n, Skip Q n) ∧
    (∃ Q, Slice P Q ∧ Q.otp = omegaType ∧ Handles Q ∧
      (¬∃ f : Row Q → R5KLowerRestart.Price, ∀ {x y}, Prior Q x y → f x < f y) ∧ ¬∃ n, Skip Q n) := by
  have low := R5KIndexedHost.belowOmega
  obtain ⟨Q,s,e,_,h,_⟩ := p.cuts capacity ((cap_lt.trans low).trans (Order.lt_succ _)).le
  letI := Q.wo
  refine ⟨⟨Q,s,e,adaptive_iff.mp (h.mpr le_rfl),type_eq.mp e⟩,?_,?_,?_⟩
  · obtain ⟨T,w,u,t,a,_⟩ := p.cuts _ (Order.succ_le_succ (cap_lt.trans low).le)
    exact ⟨T,w,u,t,fun r => (Order.lt_succ _).not_ge (a.mp r),fun _ b =>
      single_iff.mpr (Order.lt_succ_iff.mp ((slice_lt b).trans_eq u))⟩
  · have l := (R5KIndexedHost.addLt cap_lt R5KIndexedHost.omegaLt).trans low
    obtain ⟨T,w,u,t,_,b⟩ := p.cuts _ (l.trans (Order.lt_succ _)).le
    exact ⟨T,w,u,t,fun r => (lt_irrefl _ (b.mp r))⟩
  obtain ⟨T,w,u,t,_⟩ := p.cuts _ (Order.le_succ omegaType)
  exact ⟨T,w,u,t,exhausted (low.trans_eq u.symm).le⟩

theorem atCritical (h : Critical o P) : Family P ∧
    ∃ Q, Slice P Q ∧ Q.otp = mass o ∧ Handles Q ∧ ¬FairRun.graph.Script o Q ∧
      (¬∃ f : Row Q → R5KLowerRestart.Price, ∀ {x y}, Prior Q x y → f x < f y) ∧ ¬∃ n, Skip Q n := by
  have l : mass o < P.otp := ((lt_add_iff_pos_right _).mpr omega0_pos).trans_eq h.unique.symm
  have v := Moving.highMass o
  obtain ⟨Q,s,e⟩ := slice h.tree.1 l
  exact ⟨family h.tree.1 ((Order.succ_le_iff.mpr v).trans_lt l),Q,s,e,
    (R5KFullRoute.exact o).mpr e.le,fun a => e.not_lt (script_lt a),
    exhausted ((R5KIndexedHost.belowOmega.trans v).trans_eq e.symm).le⟩

#print axioms adaptive_iff
#print axioms skip_iff
#print axioms host
#print axioms barrier
#print axioms atCritical
end R5KPriceRanks
