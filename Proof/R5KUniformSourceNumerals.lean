import R5KUniformSourceStage

/-! 任意 PA 原始解释中的标准数嵌入。只对有限数输入搬运已停机运行。 -/
set_option autoImplicit false
noncomputable section
namespace R5KUniformSource.Numeric
open OneY.PairPTO OneY.PairPTO.ACA Second Calibration
open Nat.Partrec (Code)
variable {N : Type} {W : ℕ → N → N → Prop} (R : Raw W)

noncomputable def num : ℕ → N
  | 0 => R.zero
  | i+1 => R.S (num i)

theorem add (i j : ℕ) : (PA.numbers R).plus (num R i) (num R j) = num R (i+j) := by
  induction j with
  | zero => exact (PA.numbers R).add_zero _
  | succ j ih => rw [num,PA.Arithmetic.add_step,ih,Nat.add_succ,num]

theorem mul (i j : ℕ) : (PA.numbers R).times (num R i) (num R j) = num R (i*j) := by
  induction j with
  | zero => exact (PA.numbers R).mul_zero _
  | succ j ih => rw [num,PA.Arithmetic.mul_step,ih,add,Nat.mul_succ]

variable (o : IsStrictTotalOrder N (W lessIndex))
  (s : ∀ x y, ¬W lessIndex y (R.S x) ↔ W lessIndex x y)
  (p : PA.PairLaw R (PA.numbers R))
include o s in
theorem asc {i j : ℕ} (l : i < j) : W lessIndex (num R i) (num R j) := by
  induction j, l using Nat.le_induction with
  | base => exact (s _ _).mp (o.irrefl _)
  | succ j _ ih => exact o.trans _ _ _ ih ((s _ _).mp (o.irrefl _))

include o s in
theorem lt (i j : ℕ) : W lessIndex (num R i) (num R j) ↔ i < j := by
  refine ⟨fun t => ?_,asc R o s⟩
  rcases lt_trichotomy i j with l|rfl|l
  · exact l
  · exact (o.irrefl _ t).elim
  exact (o.irrefl _ (o.trans _ _ _ t (asc R o s l))).elim

include o s in
theorem inj : Function.Injective (num R) := by
  intro i j e
  exact le_antisymm (le_of_not_gt fun l => o.irrefl _ (e ▸ asc R o s l))
    (le_of_not_gt fun l => o.irrefl _ (e ▸ asc R o s l))

include o s p in
theorem pair (i j : ℕ) : num R (Nat.pair i j) = R.pair (num R i) (num R j) := by
  have h := p (num R i) (num R j)
  rw [lt R o s,mul,mul,add,add,add] at h
  rw [Nat.pair]; split
  · exact h.1 (by assumption)
  exact h.2 (by assumption)

include o s p in
theorem run {c : Code} (k : NoSearch c) (x y : ℕ) (a : Raw.standardModel.run c x y) :
    R.run c (num R x) (num R y) := by
  induction c generalizing x y with
  | zero => obtain rfl := (Raw.standardModel.zero_eq ..).mp a; exact (R.zero_eq ..).mpr rfl
  | succ => obtain rfl := (Raw.standardModel.succ_eq ..).mp a; exact (R.succ_eq ..).mpr rfl
  | left =>
    obtain ⟨u,v,rfl⟩ : ∃ u v, Nat.pair u v = x := ⟨_,_,Nat.pair_unpair x⟩
    rw [pair R o s p,R.left_eq,R.left_pair]
    exact congrArg _ (((Raw.standardModel.left_eq ..).mp a).trans (Raw.standardModel.left_pair u v))
  | right =>
    obtain ⟨u,v,rfl⟩ : ∃ u v, Nat.pair u v = x := ⟨_,_,Nat.pair_unpair x⟩
    rw [pair R o s p,R.right_eq,R.right_pair]
    exact congrArg _ (((Raw.standardModel.right_eq ..).mp a).trans (Raw.standardModel.right_pair u v))
  | pair c d ih jh =>
    obtain ⟨u,v,l,r,rfl⟩ := (Raw.standardModel.pair_eq ..).mp a
    exact (R.pair_eq ..).mpr ⟨_,_,ih k.1 _ _ l,jh k.2 _ _ r,pair R o s p u v⟩
  | comp c d ih jh =>
    obtain ⟨u,l,r⟩ := (Raw.standardModel.comp_eq ..).mp a
    exact (R.comp_eq ..).mpr ⟨_,jh k.2 _ _ l,ih k.1 _ _ r⟩
  | prec c d ih jh =>
    obtain ⟨u,v,rfl⟩ : ∃ u v, Nat.pair u v = x := ⟨_,_,Nat.pair_unpair x⟩
    rw [pair R o s p]
    induction v generalizing y with
    | zero =>
      rw [num,R.prec_zero]
      exact ih k.1 u _ ((Raw.standardModel.prec_zero c d u y).mp a)
    | succ v step =>
      obtain ⟨t,b,e⟩ := (Raw.standardModel.prec_succ c d u v y).mp a
      rw [num,R.prec_succ]
      refine ⟨_,step t b,?_⟩
      rw [← pair R o s p,← pair R o s p]
      exact jh k.2 _ _ e
  | rfind' c => cases k

include o s p in
theorem compare {c : Code} (k : NoSearch c) (x y : ℕ) :
    W (indexOf c) (num R x) (num R y) ↔ standard (indexOf c) x y := by
  rw [R.test,Raw.standardModel.test,← pair R o s p]
  obtain ⟨u,b⟩ := Raw.standardModel.total c k (Nat.pair x y)
  have l := run R o s p k _ _ b
  constructor
  · intro t
    have e : u = 1 := inj R o s (R.functional _ _ _ _ l t)
    subst u; exact b
  intro t; exact run R o s p k _ 1 t
end R5KUniformSource.Numeric
