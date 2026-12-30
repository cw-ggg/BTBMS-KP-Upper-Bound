import R5PosUniformEdge
set_option autoImplicit false
noncomputable section
namespace R5Pos.Uniform
open Ordinal R5AdmissibleDomain
open scoped Ordinal
variable {a x y t θ : Ordinal.{0}}

abbrev Complete (x : Ordinal.{0}) := ∀ n, laterE n x = x

theorem complete_next (a : Ordinal.{0}) : Complete (laterNext a) := fun n =>
  nfpFamily_fp (f:=laterE) (i:=n) (later n).first_normal _

theorem later_gt (a : Ordinal.{0}) : a < laterNext a := Order.succ_le_iff.mp (le_nfpFamily _ _)

theorem later_fn (p : Complete x) (n : ℕ) (h : θ < x) : ((later n).H θ).fn x = x :=
  Enum.down (F:=(later n).H θ) ((later n).diag_of_first (p n) h)

theorem later_level (p : Complete x) (n : ℕ) (h : θ < x) (l : t < x) :
    ((later n).H θ).level t x = x := by
  have f := (later n).diag_of_first (p n) h
  exact (congrArg (((later n).H θ).level t) f.symm).trans ((((later n).H θ).fp l).trans f)

theorem later_jump (p : Complete x) (n : ℕ) (h : a < x) : (later n).jump a < x := by
  have f := later_fn p (n+1) (((later 0).H x).pos.trans_eq (p 0))
  rw [later,Scale.next_zero] at f
  have u := (later n).first_normal
  apply lt_of_le_of_lt _ (((later n).derivative.normal.strictMono (plus (before (p 0)) h)).trans_eq f)
  exact nfp_le_fp u.monotone (isNormal_deriv (laterE n)).strictMono.le_apply (deriv_fp u _).le

theorem later_cost (p : Complete x) (n : ℕ) (h : θ < x) (l : a < x) : (later n).cost θ a < x := by
  apply lt_of_le_of_lt _ ((((later n).H θ).normal.strictMono (plus (before (p 0)) l)).trans_eq (later_fn p n h))
  apply nfpFamily_le_fp (f:=(later n).lower θ) (fun i => ((later n).H i.val).continuous.monotone)
    ((later n).H θ).normal.strictMono.le_apply
  exact fun i => ((later n).fp i.property _).le

theorem next_lt (p : Complete x) (l : a < x) : next a < x := by
  apply lt_of_le_of_lt _ ((jointBase.normal.strictMono (plus (before (p 0)) l)).trans_eq (first_fixed (p 0)))
  exact nfpFamily_le_fp (fun i => (stage i).first_normal.monotone) jointBase.normal.strictMono.le_apply
    (fun i => (derivFamily_fp (f:=E) (i:=i) (stage i).first_normal _).le)

inductive Mix (a : Ordinal.{0}) : Ordinal.{0} → Prop
  | input {y : Ordinal.{0}} : y ≤ a → Mix a y
  | first {u y : Ordinal.{0}} : Mix a u → Hull u y → Mix a y
  | joint {u : Ordinal.{0}} : Mix a u → Mix a (jointBase.fn u)
  | close {u : Ordinal.{0}} : Mix a u → Mix a (next u)
  | level (n : ℕ) {u v y : Ordinal.{0}} : Mix a u → Mix a v → Mix a y → Mix a (((later n).H u).level v y)
  | cost (n : ℕ) {u y : Ordinal.{0}} : Mix a u → Mix a y → Mix a ((later n).cost u y)
  | jump (n : ℕ) {y : Ordinal.{0}} : Mix a y → Mix a ((later n).jump y)

theorem Mix.bound (h : Mix a y) (p : Complete x) (l : a < x) : y < x := by
  induction h with
  | input u => exact u.trans_lt l
  | first _ h u => exact h.bound (before (p 0)) u
  | joint _ u => exact (jointBase.normal.strictMono u).trans_eq (first_fixed (p 0))
  | close _ u => exact next_lt p u
  | level n _ _ _ u v r => exact ((((later n).H _).regular _).strictMono r).trans_eq (later_level p n u v)
  | cost n _ _ u v => exact later_cost p n u v
  | jump n _ u => exact later_jump p n u

theorem mix_iff (a x : Ordinal.{0}) : x < laterNext a ↔ ∃ y, Mix a y ∧ x < y := by
  refine ⟨?_,fun ⟨_,h,l⟩ => l.trans (h.bound (complete_next _) (later_gt _))⟩
  intro h
  obtain ⟨s,t⟩ := lt_nfpFamily_iff.mp h
  refine ⟨_,?_,t⟩
  clear t
  induction s with
  | nil =>
    change Mix a (a+1)
    exact .first (.input le_rfl) (.sum (.input le_rfl) (by rw [←opow_zero ω];exact .exp (.input bot_le)))
  | cons i s ih =>
    rw [List.foldr_cons,laterE,Scale.firstVal,←Enum.Base.zero]
    exact .level _ ih (.input bot_le) (.input bot_le)

#print axioms mix_iff
end R5Pos.Uniform
