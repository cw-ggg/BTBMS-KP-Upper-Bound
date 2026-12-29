import R5KClosureProof
import R5KAddress

/-! Spectrum closure for K and its consequences on the original diagrams. -/
set_option autoImplicit false
namespace R5KClosure
open OneY.PairPTO OmegaY.PTO.Gap Thin GapStudy.Separation.Schema
open IBLP IBLP.Shift IBLP.WF030 OrdinalBridge
open R5KAddress (κ)
open Original (nextLimit)

theorem wordClosure : R5KAddress.WordClosure := by
  intro Q p
  obtain ⟨T,_,q,h⟩ := witness Q p
  exact ⟨_,q,h.trans_le (Declared.full_le T)⟩

theorem strict_spectrum {Q : Declared.Order} (p : Bare.proves KNamed Q) :
    epsilonAbove Q.otp < κ := by
  obtain ⟨T,q,h⟩ := wordClosure Q p
  exact h.trans_le (Bare.otp_le q)

theorem jump {a : Ordinal.{0}} (h : a < κ) : epsilonAbove a < κ := by
  obtain ⟨_,⟨Q,p,rfl⟩,l⟩ := (lt_csSup_iff' (Bare.bounded KNamed)).mp h
  exact (epsilonAbove_le (l.trans (epsilonAbove_lt _)) (epsilonAbove_fixed _)).trans_lt
    (strict_spectrum p)

theorem iterate {a : Ordinal.{0}} (h : a < κ) (n : ℕ) : epsilonAbove^[n] a < κ := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply'];exact jump ih

theorem next_iff (a : Ordinal.{0}) : a < κ ↔ nextLimit a ≤ κ := by
  rw [←level_one,level_succ]
  exact ⟨fun h => Ordinal.iSup_le fun n => (iterate h n).le,
    fun l => (epsilonAbove_lt a).trans_le ((Ordinal.le_iSup (fun n => (level 0)^[n] a) 1).trans l)⟩

theorem upper_side : R P < κ ↔ R (cut 16) < κ := R5KAddress.upper_side wordClosure

theorem lower_side : R U < κ ↔ R (cut 34) < κ := by
  rw [cut34_eq]
  exact ⟨jump,fun h => (epsilonAbove_lt _).trans h⟩

theorem P_peak : R (fromLimit 0 [3,0,1]) < κ ↔ R (run op (cut 15) toPeak) ≤ κ := by
  rw [addresses.2.1,p_exact.1,next_iff]

theorem U_peak : R (fromLimit 0 [3,0,1,1]) < κ ↔ R (run op (cut 33) toPeak) ≤ κ := by
  rw [addresses.2.2.1,u_exact.1,next_iff]

theorem K_rows {X : Diagram} (p : Inside X) (e : R X = κ)
    (i : ℕ) (a : 1 ≤ i) (b : i ≤ 32) (t : X.take 7 = cut i) :
    (i ≤ 16 ∧ R (cut 16) < κ) ∨ (i = 19 ∧ X = P) ∨ (20 ≤ i ∧ κ < R P) :=
  R5KAddress.K_rows wordClosure p e i a b t

/-- Over the full window the same argument excludes two further rows above U. -/
theorem all_rows {X : Diagram} (p : Inside X) (e : R X = κ)
    (i : ℕ) (a : 1 ≤ i) (b : i ≤ 36) (t : X.take 7 = cut i) :
    (i ≤ 16 ∧ R (run op (cut 15) toPeak) ≤ κ) ∨ (i = 19 ∧ X = P) ∨
    (20 ≤ i ∧ i ≤ 34 ∧ R (run op (cut 33) toPeak) ≤ κ ∧ κ < R P) := by
  have u := ((exact_cells p).2.1 i).mpr ⟨a,b,t⟩
  have lo : R U < κ := ((rank_lt_iff (reachable 37 (by decide)) p.path).mpr p.2.1).trans_eq e
  have lm := (rank_lt_iff (reachable 34 (by decide)) p.path).mp ((lower_side.mp lo).trans_eq e.symm)
  have cap := index_contra (realized (by decide) (by decide : 34 ≤ 36)).2 u (List.le_of_lt lm)
  rw [←P_peak,←U_peak,addresses.2.1,addresses.2.2.1]
  by_cases c : i ≤ 32
  · rcases K_rows p e i a c t with ⟨m,l⟩|h|⟨m,l⟩
    · exact .inl ⟨m,upper_side.mpr l⟩
    · exact .inr (.inl h)
    exact .inr (.inr ⟨m,cap,lo,l⟩)
  refine .inr (.inr ⟨by omega,cap,lo,?_⟩)
  by_contra! l
  apply c
  refine Nat.le_trans (index_contra (realized (by decide) (by decide : 19 ≤ 36)).2 u ?_) (by decide)
  rcases l.eq_or_lt with h|h
  · rw [TR.same_rank p.path (reachable 19 (by decide)) (e.trans h.symm)]
    exact List.le_refl _
  exact List.le_of_lt ((rank_lt_iff (reachable 19 (by decide)) p.path).mp (h.trans_eq e.symm))

#print axioms wordClosure
#print axioms jump
#print axioms upper_side
#print axioms K_rows
#print axioms all_rows
end R5KClosure
