import R5PosZetaClosure
/-! 新共同界逐点严格高于原 ζ 后继迭代界。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
namespace R5Pos.Zeta
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep
open scoped Ordinal
variable {x b y h : Expr} {c : Column} {n v i k : ℕ}
open OrdinalBridge.TbmsLower (phi phi_normal phi_pos_eq lower phi_one)
open Iter (zetaAbove zetaLimit twiceLimit)
open Ordinal

theorem zn : Order.IsNormal zeta := isNormal_deriv _

theorem zmono : Monotone zetaAbove := fun _ _ h => nfp_le_fp Iter.normal.monotone
  ((Order.succ_le_succ h).trans (le_nfp _ _)) (nfp_fp Iter.normal _).le

theorem iter_bound {a b : Ordinal.{0}} (h : a ≤ zeta b) : zetaLimit a ≤ zeta (b+ω) := by
  have u (m : ℕ) : zetaAbove^[m] a ≤ zeta (b+m) := by
    induction m with
    | zero => simpa using h
    | succ m ih =>
      rw [Function.iterate_succ_apply',Nat.cast_succ,←add_assoc]
      exact (zmono ih).trans_eq (deriv_succ Iter.eps _).symm
  exact Ordinal.iSup_le fun m => (u m).trans (zn.monotone (add_le_add le_rfl (natCast_lt_omega0 m).le))

theorem iter_twice (a : Ordinal.{0}) : twiceLimit a ≤ zeta (a+ω*ω) := by
  have u (m : ℕ) : zetaLimit^[m] a ≤ zeta (a+ω*m) := by
    induction m with
    | zero => simpa using (zn.strictMono.le_apply (x:=a))
    | succ m ih =>
      rw [Function.iterate_succ_apply',Nat.cast_succ,mul_add,mul_one,←add_assoc]
      exact iter_bound ih
  exact Ordinal.iSup_le fun m => (u m).trans (zn.monotone (add_le_add le_rfl
    (mul_le_mul_right (natCast_lt_omega0 m).le _)))

theorem improve (a : Ordinal.{0}) : twiceLimit a < threshold a := by
  let t := threshold a
  have pow : ω ^ t = t := by
    have h := threshold_fixed a 0
    rw [Nat.cast_zero,phi,if_pos rfl] at h;exact h
  have pos : 0 < t := bot_le.trans_lt (above _)
  have l : 1 < t := one_lt_omega0.trans_le ((left_le_opow _ pos).trans_eq pow)
  have u : ω < t := by
    simpa only [opow_one,pow] using (isNormal_opow one_lt_omega0).strictMono l
  have d : 1+1 < t := by simpa [one_add_one_eq_two] using (natCast_lt_omega0 2).trans u
  have r : ω * ω < t := by
    simpa only [opow_add,opow_one,pow] using (isNormal_opow one_lt_omega0).strictMono d
  have p := isPrincipal_add_omega0_opow t
  rw [pow] at p
  have z : zeta t = t := by rw [←phi_two];exact threshold_fixed a 2
  exact (iter_twice a).trans_lt ((zn.strictMono (p (above a) r)).trans_eq z)

theorem stronger (w : GlobalWO) {a : Ordinal.{0}} (h : a < B w) :
    twiceLimit a < threshold a ∧ threshold a < B w := ⟨improve a,strict w h⟩

#print axioms stronger
end R5Pos.Zeta
