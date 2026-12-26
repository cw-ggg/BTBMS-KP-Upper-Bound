import R5UpperKernelStep
import R5AdmissibleDomain

/-! Explicit bounded wrappers around one and the same weak history test.
The equations before specialization to `standard` also hold in raw models. -/
set_option autoImplicit false
namespace R5UpperKernel
open R5AdmissibleDomain OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration
open OmegaY.PTO.Sentence GapStudy.ThreeSort.Arithmetic.Primitive
open Nat.Partrec (Code)

variable (w : Code)

def reversed : Code := .comp w (.pair .right .left)

def distinct : Code := Raw.neg (Raw.con (reversed w) w)

def dBody (m : ℕ) : Code :=
  Raw.con (.comp w (.pair .left (.const (zeroStep m))))
    (.comp (Raw.allBound (distinct w)) (.pair .left .left))

def rBody : Code := Raw.con w (Raw.neg (reversed w))

def dCode (m : ℕ) := Raw.bit (dBody w m)
def rCode := Raw.bit (rBody w)

variable {w} (hw : NoSearch w)
include hw

theorem reversed_ns : NoSearch (reversed w) := ⟨hw,trivial,trivial⟩

theorem distinct_ns : NoSearch (distinct w) :=
  Raw.neg_noSearch (Raw.con_noSearch (reversed_ns hw) hw)

theorem dBody_ns (m : ℕ) : NoSearch (dBody w m) :=
  Raw.con_noSearch ⟨hw,trivial,NoSearch.const _⟩
    ⟨Raw.allBound_noSearch (distinct_ns hw),trivial,trivial⟩

theorem rBody_ns : NoSearch (rBody w) :=
  Raw.con_noSearch hw (Raw.neg_noSearch (reversed_ns hw))

section Model
variable {N : Type} [LinearOrder N] [Zero N] {P : ℕ → N → N → Prop} (R : RawModel P)

omit hw in
theorem numeral (k : ℕ) (x : N) : R.run (.const k) x (num R.toRaw k) := by
  induction k with
  | zero => exact R.zero_eval _
  | succ k ih => exact (R.comp_eval ih).mpr ((R.succ_eq _ _).mpr rfl)

omit hw in
theorem reversed_iff (w : Code) (i j : N) :
    R.run (reversed w) (R.pair i j) R.one ↔ P (indexOf w) j i :=
  (R.comp_eval (R.pair_eval (R.right_eval i j) (R.left_eval i j))).trans (R.test w j i).symm

omit hw in
theorem run_test (w : Code) (i j : N) : R.run w (R.pair i j) R.one ↔ P (indexOf w) i j :=
  (R.test w i j).symm

theorem distinct_iff (i j : N) : R.run (distinct w) (R.pair i j) R.one ↔
    ¬ (P (indexOf w) j i ∧ P (indexOf w) i j) := by
  rw [distinct,R.neg_iff _ (Raw.con_noSearch (reversed_ns hw) hw),
    R.con_iff _ _ (reversed_ns hw) hw,reversed_iff,run_test]

include R in
theorem rCode_iff (i j : N) : P (indexOf (rCode w)) i j ↔
    P (indexOf w) i j ∧ ¬ P (indexOf w) j i := by
  rw [R.test,rCode]
  change R.run (Raw.bit (rBody w)) _ R.one ↔ _
  rw [R.bit_iff _ (rBody_ns hw),rBody,R.con_iff _ _ hw (Raw.neg_noSearch (reversed_ns hw)),
    R.neg_iff _ (reversed_ns hw),reversed_iff,run_test]

theorem dCode_iff (m : ℕ) (i j : N) : P (indexOf (dCode w m)) i j ↔
    P (indexOf w) i (num R.toRaw (zeroStep m)) ∧
    ∀ k < i, ¬ (P (indexOf w) k i ∧ P (indexOf w) i k) := by
  have a : NoSearch (.comp w (.pair .left (.const (zeroStep m)))) := ⟨hw,trivial,NoSearch.const _⟩
  have b : NoSearch (.comp (Raw.allBound (distinct w)) (.pair .left .left)) :=
    ⟨Raw.allBound_noSearch (distinct_ns hw),trivial,trivial⟩
  rw [R.test,dCode]
  change R.run (Raw.bit (dBody w m)) _ R.one ↔ _
  rw [R.bit_iff _ (dBody_ns hw m),dBody,R.con_iff _ _ a b,
    R.comp_eval (R.pair_eval (R.left_eval i j) (numeral R _ _)),
    R.comp_eval (R.pair_eval (R.left_eval i j) (R.left_eval i j)),
    R.allBound_iff _ (distinct_ns hw),run_test]
  exact and_congr_right' (forall_congr' fun k => forall_congr' fun _ => distinct_iff hw R i k)
end Model
omit hw

private theorem bit_decision {c : Code} {L : ℕ → ℕ → Prop} (hc : NoSearch c)
    (h : ∀ i j, standard (indexOf (Raw.bit c)) i j ↔ L i j) : Decision (Raw.bit c) L := by
  refine ⟨Raw.bit_noSearch hc,fun i j => Part.eq_some_iff.mpr ?_⟩
  let R := RawModel.standardModel
  have e := (h i j).symm.trans (R.test _ i j)
  split
  · next t => exact e.mp t
  · next t => exact (R.bit_output c hc (R.pair i j)).resolve_right (mt e.mpr t)

private theorem standard_num (m : ℕ) : num RawModel.standardModel.toRaw m = m := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg Nat.succ ih

/-- An arbitrary implementation of `weak` may be installed here. Both
wrappers refer to that specific program in every arithmetic model. -/
def fromWeak (h : Decision w weak) (m : ℕ) : Tests m where
  d := dCode w m
  r := rCode w
  domain_test := bit_decision (dBody_ns h.1 m) (by
    intro i j
    change standard (indexOf (dCode w m)) i j ↔ domain m i
    rw [dCode_iff h.1 RawModel.standardModel,standard_num,h.exact,bounded])
  prior_test := bit_decision (rBody_ns h.1) (by
    intro i j
    change standard (indexOf (rCode w)) i j ↔ prior i j
    rw [rCode_iff h.1 RawModel.standardModel,h.exact,prior])

end R5UpperKernel
