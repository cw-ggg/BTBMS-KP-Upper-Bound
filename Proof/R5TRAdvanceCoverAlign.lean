import R5TRAdvanceCoverActual
import R5TRAdvanceBoundary
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4000
namespace R5TRAdvanceCover
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRRegistration
open R5TRAdvance.Native
open TBMS.Native (Expr Entry Column)
open TBMSY.BTBMS.NER.Raw (retain)
noncomputable section

theorem remainLE (r d : ℕ) (l q : List Entry) : (retain r d l q).length ≤ l.length := by
  induction l,q using retain.induct r d with
  | case1 => simp [retain]
  | case2 => simp [retain]
  | case3 _ _ _ _ c ihr | case4 _ _ _ _ c ihr =>
    rw [retain,c]; exact ihr.trans (by simp)
  | case5 _ _ _ _ c ihr => rw [retain,c]; exact ihr

theorem position (r d : ℕ) (l q : List Entry) (i : ℕ)
    (lo : retain r d (l.take i) q = [])
    (hi : i < l.length → retain r d (l.take (i+1)) q ≠ [])
    (rem : retain r d l q ≠ []) :
    l.length - (retain r d l q).length = i := by
  induction l,q using retain.induct r d generalizing i with
  | case1 => simp [retain] at rem
  | case2 => cases i <;> simp_all [retain]
  | case3 a l b q h ih | case4 a l b q h ih =>
    rw [retain,h] at rem ⊢
    cases i with
    | zero => exact (hi (by simp) (by simp [retain,h])).elim
    | succ i =>
      rw [List.take_succ_cons,retain,h] at lo
      have hyp := ih i lo (by simpa only [List.length_cons,Nat.succ_lt_succ_iff,
        List.take_succ_cons,retain,h] using hi) rem
      rw [List.length_cons,Nat.succ_sub (by apply remainLE)]
      exact congrArg Nat.succ hyp
  | case5 a l b q h ih =>
    rw [retain,h] at rem ⊢
    refine ih i ?_ ?_ rem
    · cases i with
      | zero => simp [retain]
      | succ i => rw [List.take_succ_cons,retain,h] at lo; exact lo
    intro h' eq
    exact hi h' (by rw [List.take_succ_cons,retain,h]; exact eq)

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def ReadTest (w t n a x y i : N) :=
  program pr_column R (R.pair w a) = R.S y → Fits R x n y i a t →
  (i < program pr_count R y → ¬Fits R x n y (R.S i) a t) →
  ¬original R w t n a x = R.zero → original R w t n a x = R.S i
end

theorem readTestStd (w t n a x y i : ℕ) : ReadTest U w t n a x y i := by
  unfold ReadTest Fits cursor part sub original
  track_std
  simp only [some_iff,clear,encode_nat]
  intro cy lo hi
  simp only [probe,cy,Option.getD_some]
  split
  · exact fun e => (e rfl).elim
  rename_i nonempty
  exact fun _ => congrArg Nat.succ (position _ _ _ _ i lo hi nonempty)

variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred) (facts : Facts M)
include facts in
theorem readTest (w t n a x y i : M.N) : ReadTest R w t n a x y i := by
  have r := transfer facts R (P:=fun B z => ReadTest B (B.left (B.left (B.left z)))
    (B.right (B.left (B.left z))) (B.left (B.right (B.left z))) (B.right (B.right (B.left z)))
    (B.left (B.right z)) (B.left (B.right (B.right z))) (B.right (B.right (B.right z))))
    (by unfold ReadTest Fits cursor part sub original; track_pr)
    (fun _ => readTestStd _ _ _ _ _ _ _)
    (R.pair (R.pair (R.pair w t) (R.pair n a)) (R.pair x (R.pair y i)))
  simp only [R.left_pair,R.right_pair] at r
  exact r
end
end R5TRAdvanceCover
