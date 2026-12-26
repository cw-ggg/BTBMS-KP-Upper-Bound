import R5TRNestPeel
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 3000
namespace R5TRNest
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRRegistration
open Primrec (fst snd const)
open R4Validity (enc)
open TBMS.Native (Expr)
noncomputable section
section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def Arrives (x n a b : N) := ∃ r, runs R x n a r = R.S b

def Extend (x n a r b d J : N) := runs R x n a R.zero = R.S a ∧
  (runs R x n a r = R.S b →
    current R x n b = R.S (R.pair (R.S (program pr_number R d)) J) → sees R b d →
    runs R x n a (R.S r) = R.S d)
end

theorem extendStd (x n a r b d J : ℕ) : Extend U x n a r b d J := by
  unfold Extend runs current sees
  simp only [program_std,pair_std,prod_std,zero_std,succ_std,ofNat_nat,encode_nat,some_iff]
  refine ⟨rfl,?_⟩
  intro w e g
  rw [walk,Function.iterate_succ_apply',←walk,w,move,Option.bind_some,jump,e,Option.bind_some]
  exact g

variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (facts : Facts M)
include facts

theorem extend (R : RawModel M.pred) (x n a r b d J : M.N) : Extend R x n a r b d J := by
  have t := transfer facts R (P:=fun B z => Extend B (B.left (B.left (B.left z)))
    (B.right (B.left (B.left z))) (B.left (B.right (B.left z))) (B.right (B.right (B.left z)))
    (B.left (B.right z)) (B.left (B.right (B.right z))) (B.right (B.right (B.right z))))
    (by unfold Extend runs current sees; track_pr) (fun _ => extendStd _ _ _ _ _ _ _)
    (R.pair (R.pair (R.pair x n) (R.pair a r)) (R.pair b (R.pair d J)))
  simp only [R.left_pair,R.right_pair] at t
  exact t

theorem arrivesSelf (R : RawModel M.pred) (x n a : M.N) : Arrives R x n a a :=
  ⟨_,(extend facts R x n a a a a a).1⟩

theorem arriveNext {x n a b d J : M.N} (w : Arrives R x n a b)
    (e : current R x n b = R.S (R.pair (R.S (program pr_number R d)) J)) (g : sees R b d) :
    Arrives R x n a d := by
  obtain ⟨r,v⟩ := w
  exact ⟨_,(extend facts R x n a r b d J).2 v e g⟩
end
end R5TRNest
