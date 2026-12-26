import R5UpperKernelCodes

/-! Fix the weak test once, then form the two indices syntactically.
No proof in S is needed to define any of these programs. -/
set_option autoImplicit false
namespace R5UpperKernel
open R5AdmissibleDomain OneY.PairPTO.ACA GapStudy.ThreeSort.Arithmetic.Primitive
open Nat.Partrec (Code)
open Primrec (const)

private theorem pr_bit : Primrec Raw.bit :=
  Code.primrec₂_comp.comp (const _) (Code.primrec₂_pair.comp (const Code.zero) Primrec.id)

theorem pr_dCode (w : Code) : Primrec (dCode w) := by
  have z : Primrec zeroStep := Primrec.encode.comp (Primrec.id.pair (const ([] : List ℕ)))
  have a := Code.primrec₂_comp.comp (const w)
    (Code.primrec₂_pair.comp (const Code.left) (Code.primrec_const.comp z))
  exact pr_bit.comp (Code.primrec₂_comp.comp (const (Code.prec .zero .left))
    (Code.primrec₂_pair.comp (const _) (pr_bit.comp a)))

/-- The only program selection. The other codes are explicit expressions
in `weakCode` and the original empty-history code `zeroStep m`. -/
noncomputable def weakCode : Code := Classical.choose (decision_exists weak_pr)

theorem weak_test : Decision weakCode weak := Classical.choose_spec (decision_exists weak_pr)

noncomputable def tests (m : ℕ) : Tests m := fromWeak weak_test m
noncomputable def program (m : ℕ) : Program m := (tests m).program
noncomputable def weakIndex := indexOf weakCode
noncomputable def dIndex (m : ℕ) := indexOf (dCode weakCode m)
noncomputable def rIndex := indexOf (rCode weakCode)

theorem indices (m : ℕ) :
    (program m).d = dIndex m ∧ (program m).r = rIndex ∧
    (tests m).d = dCode weakCode m ∧ (tests m).r = rCode weakCode := ⟨rfl,rfl,rfl,rfl⟩

theorem indices_pr : Primrec (fun m => (dIndex m,rIndex)) :=
  (indexOf_pr.comp (pr_dCode weakCode)).pair (const rIndex)

theorem domain_test (m : ℕ) : Decision (dCode weakCode m) (fun i _ => domain m i) :=
  (tests m).domain_test

theorem prior_test : Decision (rCode weakCode) prior := (tests 0).prior_test

theorem standard_indices (m : ℕ) : standard weakIndex = weak ∧
    standard (dIndex m) = (fun i _ => domain m i) ∧ standard rIndex = prior :=
  ⟨weak_test.exact,(domain_test m).exact,prior_test.exact⟩

section Model
variable {N : Type} [LinearOrder N] [Zero N] {P : ℕ → N → N → Prop} (R : RawModel P)

theorem domain_model (m : ℕ) (i j : N) : P (dIndex m) i j ↔
    P weakIndex i (OmegaY.PTO.Sentence.num R.toRaw (zeroStep m)) ∧
    ∀ k < i, ¬ (P weakIndex k i ∧ P weakIndex i k) := dCode_iff weak_test.1 R m i j

include R in
theorem prior_model (i j : N) : P rIndex i j ↔ P weakIndex i j ∧ ¬ P weakIndex j i :=
  rCode_iff weak_test.1 R i j
end Model

theorem claim_indices (m : ℕ) :
    ((tests m).claim ↔ Proves (some (dIndex m)) rIndex) ∧
    ((program m).claim ↔ Proves (some (dIndex m)) rIndex) := ⟨Iff.rfl,Iff.rfl⟩

/-- This implication preserves both named symbols. Its premise is separate
from the construction and correctness of the programs above. -/
theorem perSeed_of_proofs (h : ∀ m, Proves (some (dIndex m)) rIndex) : PerSeed :=
  fun m => ⟨program m,h m⟩

end R5UpperKernel
