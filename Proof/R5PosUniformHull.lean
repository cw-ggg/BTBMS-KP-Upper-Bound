import R5PosUniformTranslate
set_option autoImplicit false
noncomputable section
namespace R5Pos.Uniform
open Ordinal R5AdmissibleDomain
open scoped Ordinal
variable {a b x y θ t : Ordinal.{0}}

abbrev Joint (x : Ordinal.{0}) := ∀ n, E n x = x

theorem joint_next (a : Ordinal.{0}) : Joint (next a) := fun n =>
  nfpFamily_fp (f:=E) (i:=n) (stage n).first_normal _

theorem next_gt (a : Ordinal.{0}) : a < next a := Order.succ_le_iff.mp (le_nfpFamily _ _)

theorem normal_at (p : Joint x) (n : ℕ) (h : θ < x) (l : t < x) :
    ((stage n).H θ).level t x = x := by
  have f := (stage n).diag_of_first (p n) h
  exact (congrArg (((stage n).H θ).level t) f.symm).trans ((((stage n).H θ).fp l).trans f)

theorem fn_at (p : Joint x) (n : ℕ) (h : θ < x) : ((stage n).H θ).fn x = x :=
  Enum.down (F:=(stage n).H θ) ((stage n).diag_of_first (p n) h)

theorem derivative_at (p : Joint x) (n : ℕ) : deriv (E n) x = x := by
  have f := fn_at p (n+1) (((stage 0).H x).pos.trans_eq (p 0))
  rw [stage,Scale.next_zero] at f
  exact f

theorem eps (p : Joint x) : ω ^ x = x := ClosureGraph.eps (p 0)

theorem add (p : Joint x) : Ordinal.IsPrincipal (· + ·) x := by
  have u := isPrincipal_add_omega0_opow x
  rwa [eps p] at u

theorem plus (p : Joint x) (h : a < x) : Order.succ a < x := by
  have o : 1 < x := by simpa only [opow_zero,eps p] using
    (isNormal_opow one_lt_omega0).strictMono (show 0 < x from bot_le.trans_lt h)
  exact add p h o

theorem jump_lt (p : Joint x) (n : ℕ) (h : a < x) : (stage n).jump a < x := by
  have u := (stage n).first_normal
  apply lt_of_le_of_lt _ (((isNormal_deriv (E n)).strictMono (plus p h)).trans_eq (derivative_at p n))
  exact nfp_le_fp u.monotone (isNormal_deriv (E n)).strictMono.le_apply (deriv_fp u _).le

theorem cost_lt (p : Joint x) (n : ℕ) (h : θ < x) (l : a < x) : (stage n).cost θ a < x := by
  apply lt_of_le_of_lt _ ((((stage n).H θ).normal.strictMono (plus p l)).trans_eq (fn_at p n h))
  apply nfpFamily_le_fp (f:=(stage n).lower θ) (fun i => ((stage n).H i.val).continuous.monotone)
    ((stage n).H θ).normal.strictMono.le_apply
  exact fun i => ((stage n).fp i.property _).le

/-- 参数为 a，允许有限次混合各层闭包运算。 -/
inductive Hull (a : Ordinal.{0}) : Ordinal.{0} → Prop
  | input {y : Ordinal.{0}} : y ≤ a → Hull a y
  | sum {y z : Ordinal.{0}} : Hull a y → Hull a z → Hull a (y+z)
  | exp {y : Ordinal.{0}} : Hull a y → Hull a (ω ^ y)
  | level (n : ℕ) {u v y : Ordinal.{0}} : Hull a u → Hull a v → Hull a y → Hull a (((stage n).H u).level v y)
  | cost (n : ℕ) {u y : Ordinal.{0}} : Hull a u → Hull a y → Hull a ((stage n).cost u y)
  | jump (n : ℕ) {y : Ordinal.{0}} : Hull a y → Hull a ((stage n).jump y)

theorem Hull.bound (h : Hull a y) (p : Joint x) (l : a < x) : y < x := by
  induction h with
  | input u => exact u.trans_lt l
  | sum _ _ u v => exact add p u v
  | exp _ u => exact ((isNormal_opow one_lt_omega0).strictMono u).trans_eq (eps p)
  | level n _ _ _ u v r => exact ((((stage n).H _).regular _).strictMono r).trans_eq (normal_at p n u v)
  | cost n _ _ u v => exact cost_lt p n u v
  | jump n _ u => exact jump_lt p n u

theorem hull_iff (a x : Ordinal.{0}) : x < next a ↔ ∃ y, Hull a y ∧ x < y := by
  refine ⟨?_,fun ⟨_,h,l⟩ => l.trans (h.bound (joint_next _) (next_gt _))⟩
  intro h
  obtain ⟨s,t⟩ := lt_nfpFamily_iff.mp h
  refine ⟨_,?_,t⟩
  clear t
  induction s with
  | nil =>
    change Hull a (a+1)
    exact .sum (.input le_rfl) (by rw [←opow_zero ω];exact .exp (.input bot_le))
  | cons i s ih =>
    rw [List.foldr_cons,E,Scale.firstVal,←Enum.Base.zero]
    exact .level _ ih (.input bot_le) (.input bot_le)

#print axioms hull_iff
end R5Pos.Uniform
