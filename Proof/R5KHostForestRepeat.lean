import R5KHostForestRespond

/-! 任意抽稀、换票、增加其他行之后，整块无限复现仍须在左侧被容量吸收。 -/
set_option autoImplicit false
noncomputable section
namespace R5KHostForest
open OneY.PairPTO OneY.PairPTO.ACA Calibration OmegaY.PTO.Gap
open Ordinal R5KFullRoute R5KUniformSource R5KFairOrdinary
open R5KWideTransfer (Game count iff_game)
open R5TRExtraComplete (globalWO)
open scoped Classical Ordinal

variable {E : BTBMS.Std} {a : ℕ} {Q : Declared.Order} {d x : O}

theorem repeats_iff : x + d = d ↔ x * ω ≤ d := by
  by_cases z : x = 0
  · simp [z]
  have h := isNormal_mul_right (bot_lt_iff_ne_bot.mpr z : 0 < x)
  constructor
  · intro e
    apply (h.le_iff_forall_le isSuccLimit_omega0).mpr
    intro y l
    obtain ⟨n,rfl⟩ := lt_omega0.mp l
    change x * (n : O) ≤ d
    clear l
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,show (n : O) + 1 = 1 + n by rw [← Nat.cast_one (R:=O),← Nat.cast_add,← Nat.cast_add,Nat.add_comm],mul_add,mul_one]
      exact (add_le_add le_rfl ih).trans_eq e
  intro hi
  have t : x + x * ω = x * ω := by
    rw [← mul_one x,show x * 1 * ω = x * ω by rw [mul_one],← mul_add,
      show 1 + (ω : O) = ω by simpa only [opow_one] using (isPrincipal_add_omega0_opow 1).add_eq_right (show (1 : O) < ω ^ (1 : O) by simpa only [opow_one] using one_lt_omega0)]
  calc
    _ = x + (x * ω + (d - x * ω)) := by rw [Ordinal.add_sub_cancel_of_le hi]
    _ = d := by rw [← add_assoc,t,Ordinal.add_sub_cancel_of_le hi]

structure Returns (Q : Declared.Order) (x : O) where
  label : ℕ → ℕ
  inc : StrictMono label
  part : ∀ n, Piece (label n)
  size : ∀ n, (part n).seq.otp = x
  same : Q.rel = host.rel
  keep : ∀ n i, key i = label n → inside Q i

theorem Returns.bound (t : Returns Q x) : x * ω ≤ Q.otp := by
  let P := (t.part 0).seq
  letI := P.wo
  letI := Q.wo
  have ex (n) : Nonempty (Prior P ≃r Prior (t.part n).seq) := by
    letI := (t.part n).seq.wo
    exact type_eq.mp ((t.size 0).trans (t.size n).symm)
  let e n := Classical.choice (ex n)
  let r := Prod.Lex ((· < ·) : ℕ → ℕ → Prop) (Prior P)
  have k (n) (i : Row P) : key (e n i).val = t.label n :=
    ((t.part n).rows _).mp (e n i).property
  let f (j : ℕ × Row P) : Row Q := ⟨(e j.1 j.2).val,t.keep _ _ (k _ _)⟩
  have l (i j) (h : r i j) : Prior Q (f i) (f j) := by
    change standard Q.rel _ _
    rw [t.same]
    cases h with
    | @left a b i j p =>
      apply (R5KSeedSource.lex_iff RawModel.standardModel _ _).mpr
      exact .inl ((k _ _).trans_lt ((t.inc p).trans_eq (k _ _).symm))
    | @right a i j p =>
      rw [← (t.part a).same]
      exact (e a).map_rel_iff.mpr p
  have u := (RelEmbedding.ofMonotone f l).ordinal_type_le
  rw [show type r = P.otp * ω from (type_prod_lex ..).trans (by rw [type_nat_lt]; rfl),
    show P.otp = x from t.size 0] at u
  exact u

theorem Returns.must (t : Returns Q x) (p : Game E Q) : x + count E = count E :=
  repeats_iff.mpr (t.bound.trans (iff_game.mp p))

theorem Returns.physical (t : Returns Q x) (m : ℕ) (p : R5KGraphCeiling.Check (Prior Q) (below m)) :
    x + ρ (seed m) = ρ (seed m) := by
  letI := Q.wo
  letI := globalWO
  exact repeats_iff.mpr (t.bound.trans ((R5KGraphCeiling.check_iff.mp p).trans_eq
    (type_subrel _ _)))
end R5KHostForest
