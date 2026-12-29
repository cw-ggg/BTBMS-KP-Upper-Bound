import R5KBandsIterateFloor
import R5KClosureReview

/-! 在同一个层序中实现所有低于给定指标的塔，允许超限指标。 -/
set_option autoImplicit false
noncomputable section
namespace R5KBandsIterate
open Ordinal OneY.PairPTO OneY.PairPTO.Calibration OmegaY.PTO Gap Thin R5KFullRoute
open R5KIndexedHost (RealSource exactSource)
namespace Layers
open R5KClosureReview
variable (B C : Presentation)

theorem room (θ : O) {j k : ℕ} {x : O} (h : x < height B C j)
    (l : R5KClosureReview.pos C j + omega0 ^ Order.succ θ ≤ R5KClosureReview.pos C k) :
    tower θ x ≤ ceiling B C k := by
  induction θ using WellFoundedLT.induction generalizing x j k with
  | ind θ ih =>
    by_cases b : θ = 0
    · subst θ
      rw [← Nat.cast_zero (R:=O),finite]
      exact level_room B C 0 h (by simpa using l)
    rw [pos_eq b]
    apply Ordinal.iSup_le
    rintro ⟨γ,a⟩
    have s := (add_le_add_right (opow_le_opow_right omega0_pos
      (Order.succ_le_succ (Order.succ_le_iff.mpr a))) (R5KClosureReview.pos C j)).trans l
    rw [opow_succ] at s
    obtain ⟨f,e,u,w⟩ := sequence C (opow_pos _ omega0_pos) s
    apply Ordinal.iSup_le
    intro m
    suffices (tower γ)^[m] x < height B C (f m) from this.le.trans (past B C (u m))
    induction m with
    | zero => rw [e]; exact h
    | succ m z =>
      rw [Function.iterate_succ_apply']
      exact (ih γ a z (w m).le).trans_lt (R5KClosureReview.gap B C _)

theorem fitTower {x θ : O} (h : x ≤ B.otp) (c : PrimrecRel C.lt)
    (w : omega0 ^ Order.succ θ < C.otp) : tower θ x < (program B C c).otp := by
  letI := C.wo
  obtain ⟨j,hj⟩ := typein_surj C.lt ((opow_pos _ omega0_pos).trans w)
  obtain ⟨k,hk⟩ := typein_surj C.lt w
  have v : R5KClosureReview.pos C j + omega0 ^ Order.succ θ ≤ R5KClosureReview.pos C k := by unfold R5KClosureReview.pos; rw [hj,hk,zero_add]
  exact ((room B C θ (h.trans_lt (R5KClosureReview.start B C j)) v).trans_lt (R5KClosureReview.gap B C k)).trans_le
    (block B C k).ordinal_type_le
end Layers

variable {P Q : Declared.Order} {x θ : O}

theorem towerWitness (p : provable P) (q : provable Q) :
    ∃ T : Presentation, NoSearch T.index ∧ RealSource (Declared.ofFull T) ∧ T.otp < κ ∧
      ∀ x ≤ P.otp, ∀ θ ≤ Q.otp, tower θ x < T.otp := by
  obtain ⟨T,n,r,u⟩ := R5KClosureReview.protected_sum P Q p q
  refine ⟨T,n,R5KIndexedHost.real r,R5KStrictAudit.below_norm n r,?_⟩
  intro x a θ b
  have norm := (isNormal_opow one_lt_omega0.{0}).strictMono
  have l := (b.trans Q.bound).trans_lt (epsilonAbove_lt _)
  have i : 1 < epsilonAbove Q.full.otp := by
    have v : 0 < epsilonAbove Q.full.otp := bot_le.trans_lt l
    simpa only [opow_zero,epsilonAbove_fixed] using norm v
  have pr := isPrincipal_add_omega0_opow (epsilonAbove Q.full.otp)
  rw [epsilonAbove_fixed] at pr
  have t : omega0 ^ Order.succ θ < epsilonAbove Q.full.otp :=
    (norm (pr l i)).trans_eq (epsilonAbove_fixed _)
  exact (Layers.fitTower P.full (R5KClosure.whole Q.full) (a.trans P.bound)
    (R5KClosure.sum_pr _) (t.trans_le (R5KClosure.dominates _))).trans u

theorem towerK (a : x < κ) (b : θ < κ) : tower θ x < κ := by
  obtain ⟨P,e,p⟩ := exactSource a
  obtain ⟨Q,f,q⟩ := exactSource b
  obtain ⟨_,_,_,h,t⟩ := towerWitness p.1 q.1
  exact (t _ e.ge _ f.ge).trans h

theorem bothClosed (o : OrderD) (a : x < combined o) (b : θ < combined o) :
    tower θ x < combined o := by
  obtain ⟨l,m⟩ := lt_min_iff.mp a
  obtain ⟨s,t⟩ := lt_min_iff.mp b
  exact lt_min (towerK l s) (closed o m t)

theorem orbitK (h : x < κ) (n : ℕ) : cross^[n] x < κ := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact towerK ih ih

theorem limitK (x : O) : x < κ ↔ limit x ≤ κ :=
  ⟨fun h => Ordinal.iSup_le fun n => (orbitK h n).le,
    fun h => ((growth _ _).trans (limit_above x)).trans_le h⟩

end R5KBandsIterate
