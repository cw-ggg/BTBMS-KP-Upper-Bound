import R5KIndexedHostClosure
import R5KFairBoundarySource
set_option autoImplicit false
noncomputable section
namespace R5KIndexedHost
open Ordinal OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin GapStudy.Separation
open R5KLogic R4Logic R5KWorlds
open R5KFairBoundary (Dom rel)
open R5KFairSimultaneous (Essential)
open R5KFairCheckpoint (target)

variable {P Q : Declared.Order} {x y : O}

/-- 每个极小真源的任意证明树均可用自己的预算。 -/
def RealSource (Q : Declared.Order) := Bare.proves Schema.KNamed Q ∧
  ∃ (F : Set Formula) (d : Tree F false true [goal Q]) (m : ℕ),
    Essential Q F ∧ 2 ≤ m ∧ d.height+1 < m ∧ d.cuts < m

theorem real (p : Bare.proves Schema.KNamed Q) : RealSource Q := by
  obtain ⟨F,h⟩ := R5KFairBoundary.source p
  obtain ⟨d⟩ := h.proof
  exact ⟨p,F,d,d.budget,h,d.bounds⟩

theorem exactSource (h : x < target) : ∃ Q : Declared.Order, Q.otp = x ∧ RealSource Q := by
  obtain ⟨Q,p,e⟩ := R5KFairBoundary.spectrum h
  exact ⟨Q,e,real p⟩

theorem sourceOfType (h : x ≤ alpha) : ∃ Q : Declared.Order, Q.otp = x ∧ RealSource Q :=
  exactSource (h.trans_lt belowK)

theorem rankLower (i : Dom P) : @typein _ (rel P) P.wo i ≤ rank P i.val := by
  letI := P.wo
  letI := P.full.wo
  induction i using P.wo.wf.induction with
  | h i ih =>
    by_contra! l
    obtain ⟨j,e⟩ := typein_surj (rel P) (l.trans (typein_lt_type _ i))
    have ji := (typein_lt_typein (rel P)).mp (e.trans_lt l)
    have a : P.full.lt j.val i.val := (Declared.within j.property i.property).mpr ji
    exact ((typein_lt_typein P.full.lt).mpr a).not_ge (e.ge.trans (ih j ji))

theorem outside {i : ℕ} (h : ¬Descent.inside standard P.dom i) : rank P i ≤ i := by
  induction i using P.full.wo.wf.induction with
  | h i ih =>
    by_contra! l
    obtain ⟨j,a,e⟩ := predecessor P l
    obtain ⟨m,t⟩ := (Declared.outside h).mp a
    rw [standard_less] at t
    exact (Nat.cast_lt.mpr t : (j : O) < i).not_ge (e.ge.trans (ih j a m))

theorem rankUpper (i : Dom P) : rank P i.val ≤ omega0 + @typein _ (rel P) P.wo i := by
  letI := P.wo
  induction i using P.wo.wf.induction with
  | h i ih =>
    by_contra! l
    obtain ⟨j,a,e⟩ := predecessor P l
    by_cases m : Descent.inside standard P.dom j
    · have b : rel P ⟨j,m⟩ i := (Declared.within m i.property).mp a
      exact (add_lt_add_right ((typein_lt_typein (rel P)).mpr b) omega0).not_ge
        (e.ge.trans (ih _ b))
    exact (natCast_lt_omega0 j).not_ge (le_self_add.trans (e.ge.trans (outside m)))

/-- 原域和补全域分别取点。截段保持宿主关系码及准确标准域。 -/
theorem sectionAt (p : Bare.proves Schema.KNamed P) (h : x < P.otp) :
    ∃ (i : Dom P) (Q : Declared.Order), @typein _ (rel P) P.wo i = x ∧
      x ≤ rank P i.val ∧ rank P i.val ≤ omega0 + x ∧
      Q.rel = P.rel ∧ Q.otp = x ∧ RealSource Q ∧
      ∀ j, Descent.inside standard Q.dom j ↔
        Descent.inside standard P.dom j ∧ standard P.rel j i.val := by
  letI := P.wo
  obtain ⟨i,e⟩ := typein_surj (rel P) h
  obtain ⟨Q,a,b,c,d⟩ := R5KFairBoundary.cut p i
  exact ⟨i,Q,e,e.ge.trans (rankLower i),(rankUpper i).trans_eq (congrArg (omega0 + ·) e),
    a,c.trans e,real b,d⟩

theorem fullAt (h : x < P.otp) : ∃ i, rank P i = x := by
  letI := P.full.wo
  exact typein_surj P.full.lt (h.trans_le P.bound)

theorem alphaFixed (k : ℕ) : level k alpha = alpha := by
  have lim : Order.IsSuccLimit alpha := Ordinal.isSuccLimit_iff.mpr
    ⟨zeroLt.ne',Order.isSuccPrelimit_iff_succ_lt.mpr fun _ h => succLt h⟩
  exact le_antisymm (((normal k).le_iff_forall_le lim).mpr fun _ l => (levelLt k l).le)
    (normal k).strictMono.le_apply

theorem host : ∃ P : Declared.Order, P.otp = alpha ∧ P.full.otp = alpha ∧ RealSource P := by
  obtain ⟨P,e,p⟩ := sourceOfType le_rfl
  have principal := isPrincipal_add_omega0_opow alpha
  rw [show omega0 ^ alpha = alpha from alphaFixed 0] at principal
  have u := R5KFairLevels.padding P
  rw [e,principal.add_eq_right omegaLt] at u
  exact ⟨P,e,le_antisymm u (e.ge.trans P.bound),p⟩

theorem interval (h : y < alpha) :
    ∃ P : Declared.Order, P.otp = alpha ∧ P.full.otp = alpha ∧ RealSource P ∧
      ∀ x ≤ y, ∃ (i : Dom P) (Q : Declared.Order), @typein _ (rel P) P.wo i = x ∧
        x ≤ rank P i.val ∧ rank P i.val ≤ omega0 + x ∧
        Q.rel = P.rel ∧ Q.otp = x ∧ RealSource Q ∧
        ∀ j, Descent.inside standard Q.dom j ↔
          Descent.inside standard P.dom j ∧ standard P.rel j i.val := by
  obtain ⟨P,e,f,p⟩ := host
  exact ⟨P,e,f,p,fun _ l => sectionAt p.1 ((l.trans_lt h).trans_eq e.symm)⟩

#print axioms host
#print axioms interval
end R5KIndexedHost
