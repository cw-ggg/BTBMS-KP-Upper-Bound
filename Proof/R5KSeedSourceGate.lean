import R5KSeedSourceProof

/-! 按整块标签的自然序相加。分支只运行选中的程序。 -/
set_option autoImplicit false
noncomputable section
namespace R5KSeedSource
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration Geo OmegaY.PTO Gap
open Nat.Partrec (Code)

def gate (c d : Code) : Code := .comp (.prec (.const 1) (.comp d .left)) (.pair .id (Raw.bit c))
def switch (c d e : Code) : Code := both (gate c d) (gate (Raw.neg c) e)

def cmp := Raw.lt (.comp .left .left) (.comp .left .right)
def lex := indexOf (gate (Raw.neg cmp) (Denumerable.ofNat Code relation))
def test (a : ℕ) := Raw.lt (.comp .left .left) (.const a)
def code : Option ℕ → Code
  | none => .const 1
  | some n => Denumerable.ofNat Code n

def either (a : ℕ) (p q : Option ℕ) := some (indexOf (switch (test a) (code p) (code q)))

variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

theorem gate_iff {c : Code} (hc : NoSearch c) (d : Code) (x : N) :
    R.run (gate c d) x R.one ↔ (R.run c x R.one → R.run d x R.one) := by
  rw [← R.bit_iff c hc]
  rcases R.bit_output c hc x with h|h
  · rw [gate,R.comp_eval (R.pair_eval (identity_run R x) h),R.prec_zero]
    exact iff_of_true (R.one_eval _) (fun v => (R.one_ne_zero ((R.run_iff h).mp v)).elim)
  rw [gate,R.comp_eval (R.pair_eval (identity_run R x) h),imp_iff_right h]
  unfold RawModel.one
  rw [R.prec_succ]
  exact ⟨fun ⟨_,_,k⟩ => (R.comp_eval (R.left_eval _ _)).mp k,
    fun k => ⟨_,(R.prec_zero ..).mpr (R.one_eval x),(R.comp_eval (R.left_eval _ _)).mpr k⟩⟩

theorem run_index (i : ℕ) (x y : N) :
    R.run (Denumerable.ofNat Code i) (R.pair x y) R.one ↔ W i x y := by
  rw [RawModel.one,← R.test,indexOf,Denumerable.encode_ofNat]

theorem code_iff (d : Option ℕ) (x : N) : R.run (code d) (R.pair x x) R.one ↔
    Descent.inside W d x := by
  cases d with
  | none => exact iff_of_true (R.one_eval _) trivial
  | some i => exact run_index R i x x

theorem lex_iff (x y : N) : W lex x y ↔ R.left x < R.left y ∨ W relation x y := by
  have k : NoSearch cmp := Raw.lt_noSearch ⟨trivial,trivial⟩ ⟨trivial,trivial⟩
  have e : R.run cmp (R.pair x y) R.one ↔ R.left x < R.left y := by
    rw [cmp,R.lt_iff (.comp .left .left) (.comp .left .right) ⟨trivial,trivial⟩ ⟨trivial,trivial⟩]
    simp only [R.comp_eval (R.left_eval x y),R.comp_eval (R.right_eval x y),R.left_eq]
    exact ⟨fun ⟨_,_,rfl,rfl,h⟩ => h,fun h => ⟨_,_,rfl,rfl,h⟩⟩
  rw [lex,R.test]
  exact (gate_iff R (Raw.neg_noSearch k) _ _).trans (by
    rw [R.neg_iff _ k,e,run_index]; exact imp_iff_or_not.trans (by simp only [not_not,or_comm]))

theorem asc (x y : N) (l : W lex x y) : R.left x ≤ R.left y := by
  rcases (lex_iff R x y).mp l with u|u
  · exact u.le
  have h := edge R (R.left x) (R.left y) (R.right x) (R.right y)
  rw [R.pair_unpair,R.pair_unpair] at h
  exact ((h.mp u).1).le

theorem either_iff (a : ℕ) (p q : Option ℕ) (x : N) :
    Descent.inside W (either a p q) x ↔
      (R.left x < num R a ∧ Descent.inside W p x) ∨ (¬ R.left x < num R a ∧ Descent.inside W q x) := by
  have k : NoSearch (test a) := Raw.lt_noSearch ⟨trivial,trivial⟩ (NoSearch.const _)
  have e : R.run (test a) (R.pair x x) R.one ↔ R.left x < num R a := by
    rw [test,R.lt_iff (.comp .left .left) (.const a) ⟨trivial,trivial⟩ (NoSearch.const a)]
    simp only [R.comp_eval (R.left_eval x x),R.left_eq,R.run_iff (constant R a _)]
    exact ⟨fun ⟨_,_,rfl,rfl,h⟩ => h,fun h => ⟨_,_,rfl,rfl,h⟩⟩
  simp only [either,Descent.inside,R.test]
  refine (both_iff R _ _ _).trans ?_
  rw [gate_iff R k,gate_iff R (Raw.neg_noSearch k),R.neg_iff _ k,e,code_iff,code_iff]
  by_cases h : R.left x < num R a <;> simp [h,Descent.inside]
end R5KSeedSource
