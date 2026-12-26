import R5UpperSeedsSmall

/-! A single scanner over the fixed weak comparison of R5UpperKernel. -/
set_option autoImplicit false
namespace R5UpperSeeds
open R5AdmissibleDomain R5UpperKernel
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration
open GapStudy.ThreeSort.Arithmetic.Primitive OmegaY.PTO.Sentence
open Nat.Partrec (Code)

noncomputable def appendCode := Classical.choose (decision_exists appendOne_pr)

theorem appendTest : Decision appendCode appendOne :=
  Classical.choose_spec (decision_exists appendOne_pr)

private noncomputable def body := Raw.con (.comp weakCode (.pair .left .left))
  (Raw.con (.comp weakCode (.pair .right .right)) appendCode)

private theorem body_ns : NoSearch body := Raw.con_noSearch ⟨weak_test.1,trivial,trivial⟩
  (Raw.con_noSearch ⟨weak_test.1,trivial,trivial⟩ appendTest.1)

noncomputable def scanIndex := indexOf (Raw.bit body)

theorem scan_model {N : Type} [LinearOrder N] [Zero N] {P : ℕ → N → N → Prop}
    (R : RawModel P) (i j : N) : P scanIndex i j ↔
    P weakIndex i i ∧ P weakIndex j j ∧ P (indexOf appendCode) i j := by
  have l : NoSearch (.comp weakCode (.pair .left .left)) := ⟨weak_test.1,trivial,trivial⟩
  have r : NoSearch (.comp weakCode (.pair .right .right)) := ⟨weak_test.1,trivial,trivial⟩
  rw [scanIndex,R.test]
  change R.run (Raw.bit body) _ R.one ↔ _
  rw [R.bit_iff _ body_ns,body,R.con_iff _ _ l (Raw.con_noSearch r appendTest.1),
    R.con_iff _ _ r appendTest.1,R.comp_eval (R.pair_eval (R.left_eval i j) (R.left_eval i j)),
    R.comp_eval (R.pair_eval (R.right_eval i j) (R.right_eval i j)),weakIndex,
    R.test weakCode i i,R.test weakCode j j,R.test appendCode]
  rfl

theorem standard_scan : standard scanIndex = follows := by
  funext i j
  apply propext
  rw [scan_model RawModel.standardModel,weakIndex,weak_test.exact,appendTest.exact]
  rfl

noncomputable def native : Scan where
  e := Raw.bit body
  test := by
    refine ⟨Raw.bit_noSearch body_ns,fun i j => Part.eq_some_iff.mpr ?_⟩
    let R := RawModel.standardModel
    have e : follows i j ↔ R.run (Raw.bit body) (R.pair i j) R.one := by
      rw [←standard_scan,scanIndex,R.test]; rfl
    split
    · next t => exact e.mp t
    · next t => exact (R.bit_output body body_ns (R.pair i j)).resolve_right (mt e.mpr t)

/-- The guarded domain is a subdomain in every model. It is exactly the
original one on the standard numbers by `Program.dom`. -/
def Matches {m : ℕ} (q : Program m) := q.r = rIndex ∧
  ∀ {N : Type} [LinearOrder N] [Zero N] {P : ℕ → N → N → Prop} (R : RawModel P)
    (i : N), P q.d i i → P weakIndex i (num R.toRaw (zeroStep m)) ∧
      ∀ k < i, ¬ (P weakIndex k i ∧ P weakIndex i k)

theorem seedProof {m : ℕ} (h : native.Stops m) : ∃ q : Program m, Matches q ∧ q.claim := by
  obtain ⟨q,e,t,u⟩ := native.proof weak_test (tests m) h
  exact ⟨q,⟨e,fun R i a => (domain_model R m i i).mp (u R i a)⟩,t⟩

theorem smallProof {m : ℕ} (h : m ≤ 1) : ∃ q : Program m, Matches q ∧ q.claim :=
  seedProof (native.small h)

theorem perSeed (higher : ∀ m, 2 ≤ m → native.Stops m) : PerSeed := by
  intro m
  obtain ⟨q,_,p⟩ := seedProof (m := m) (by
    rcases Nat.lt_or_ge m 2 with h|h
    · exact native.small (by omega)
    exact higher m h)
  exact ⟨q,p⟩

theorem bound (higher : ∀ m, 2 ≤ m → native.Stops m) :
    ∃ v : GlobalWO, B v ≤ sizeS := upper (perSeed higher)

end R5UpperSeeds
