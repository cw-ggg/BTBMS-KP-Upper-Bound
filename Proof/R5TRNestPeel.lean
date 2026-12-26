import R5TRNestRoute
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
open R5TRPropagate (limit zeros index)

theorem walk_le {x : Expr} {n : ℕ} {a b : Addr} {r : ℕ} (w : walk x n a r = some b) :
    number b ≤ number a := by
  induction r generalizing a with
  | zero => cases w; exact le_rfl
  | succ r ih =>
    rw [walk,Function.iterate_succ_apply] at w
    change (move x n)^[r] (jump x n a) = some b at w
    cases e : jump x n a with
    | none =>
      rw [e,Function.iterate_fixed (show move x n none = none from rfl)] at w
      contradiction
    | some d =>
      rw [e] at w
      obtain ⟨_,_,z⟩ := Option.bind_eq_some_iff.mp e
      exact (ih w).trans (le_of_lt (by rw [resolved _ _ _ z]; exact BTBMS.ColAddr.resolve_lt (res.mp z)))

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)
def current (x n a : N) := program pr_residual R (R.pair (R.pair x n) a)

def Peel (x n a r b d J : N) := runs R x n a r = R.S b →
  program pr_number R b < program pr_number R a →
  current R x n a ≠ R.zero ∧
  (current R x n a = R.S (R.pair (R.S (program pr_number R d)) J) → sees R a d →
    runs R x n a (R.S R.zero) = R.S d ∧ ¬program pr_number R d < program pr_number R b ∧
    runs R x n d (program pr_sub R (R.pair r (R.S R.zero))) = R.S b)
end

theorem peelStd (x n a r b d J : ℕ) : Peel U x n a r b d J := by
  unfold Peel runs current sees
  simp only [program_std,pair_std,prod_std,zero_std,succ_std,ofNat_nat,encode_nat,some_iff]
  intro w h
  cases r with
  | zero =>
    have e := Option.some.inj (show some (ofNat Addr a) = some (ofNat Addr b) from w)
    rw [e] at h; exact (lt_irrefl _ h).elim
  | succ r =>
    rw [walk,Function.iterate_succ_apply] at w
    constructor
    · intro e
      have z := encode_injective (a₁:=residual (ofNat Expr x) n (ofNat Addr a)) (a₂:=none) e
      have v : move (ofNat Expr x) n (some (ofNat Addr a)) = none := by rw [move,Option.bind_some,jump,z]; rfl
      rw [v,Function.iterate_fixed (show move (ofNat Expr x) n none = none from rfl)] at w
      contradiction
    intro e g
    have first : move (ofNat Expr x) n (some (ofNat Addr a)) = some (ofNat Addr d) := by
      rw [move,Option.bind_some,jump,e,Option.bind_some]; exact g
    rw [first] at w
    exact ⟨first,not_lt.mpr (walk_le w),w⟩

variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred) (facts : Facts M)
include facts

theorem peel (x n a r b d J : M.N) : Peel R x n a r b d J := by
  have t := transfer facts R (P:=fun B z => Peel B (B.left (B.left (B.left z)))
    (B.right (B.left (B.left z))) (B.left (B.right (B.left z))) (B.right (B.right (B.left z)))
    (B.left (B.right z)) (B.left (B.right (B.right z))) (B.right (B.right (B.right z))))
    (by unfold Peel runs current sees; track_pr) (fun _ => peelStd _ _ _ _ _ _ _)
    (R.pair (R.pair (R.pair x n) (R.pair a r)) (R.pair b (R.pair d J)))
  simp only [R.left_pair,R.right_pair] at t
  exact t

theorem current_eq {x a c : M.N} (u : program pr_column R (R.pair x a) = R.S c) (n : M.N) :
    current R x n a = R5TRPropagate.entry R c (index R c n) := by
  have t := transfer facts R (P:=fun B z =>
    let y := B.left z
    let b := B.left (B.right z)
    let i := B.right (B.right z)
    let e := current B (B.left y) i (B.right y)
    program pr_column B y = B.S b →
      (i < limit B b → e = R5TRPropagate.entry B b i) ∧
      (¬i < limit B b → e = R5TRPropagate.entry B b (limit B b))) (by
        dsimp only; unfold current R5TRPropagate.entry limit; track_pr) (by
        intro z
        dsimp only; unfold current R5TRPropagate.entry limit
        track_std
        rw [unpair (α:=Expr) (β:=Addr),some_iff]
        intro h
        rw [residual,h,Option.bind_some]
        simp only [encode_nat]
        exact ⟨fun l => by rw [min_eq_left l.le],fun l => by rw [min_eq_right (le_of_not_gt l)]⟩)
    (R.pair (R.pair x a) (R.pair c n))
  simp only [R.left_pair,R.right_pair] at t
  unfold index
  by_cases h : n < limit R c
  · rw [min_eq_left h.le]; exact (t u).1 h
  rw [min_eq_right (le_of_not_gt h)]; exact (t u).2 h
end
end R5TRNest
