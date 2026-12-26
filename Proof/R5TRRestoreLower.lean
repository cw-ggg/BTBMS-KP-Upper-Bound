import R5TRClosedTransfer
import R5TRRestoreOld
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TRRestore
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open R5TRSplit
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window)
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) {D : Frozen G}
  {W : Window G} {F : M.F} {p q x y : M.R} {n : ℕ} {i a H b J j l r k s t d z : M.N}

open R5TRNeighbors
open R5TRPropagate (event limit Table)
variable {f} {tok u v γ α β : M.R}
open R5TRBooks (domain domainAt pos compareAt Lex)
open R5TRLastWord (Reads)
variable (facts : Facts M)
local notation "A" => frozen W f facts
local notation "tag₁" => stamp G (G.pair q tok)
local notation "start₀" => event G G.zero false
local notation "C₁" => R5TRLastWord.C f W facts
local notation "L₁" => R5TRLastWord.L f W facts
open R5TRClosed (lower lowerCol pr_norm)
def lowered (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k+2 => (k-d) + 2

theorem mappedDown (d n : ℕ) :
    (tapes (encode (lower d (ofNat Expr n)))).1 = (tapes n).1.map (lowered d) ∧
    (tapes (encode (lowerCol d (ofNat Column n)))).2 = (tapes n).2.map (lowered d) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp only [expr_zero,col_zero,R5TRClosed.lower,lowerCol,
        show encode Expr.nil = 0 from rfl,show encode Column.nil = 0 from rfl,tapes_zero,List.map_nil,and_self]
    | succ j =>
      have a := ih _ (Nat.lt_succ_of_le (Nat.unpair_left_le j))
      have b := ih _ (Nat.lt_succ_of_le (Nat.unpair_right_le j))
      have c := ih _ (Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le j)))
      rw [tapes_step]
      simp only [mix]
      have hx := expr_snoc j.unpair.1 j.unpair.2
      have hc := col_snoc j.unpair.1 j.unpair.2.unpair.1 j.unpair.2.unpair.2
      rw [Nat.pair_unpair] at hx
      rw [Nat.pair_unpair,Nat.pair_unpair] at hc
      rw [hx,hc,R5TRClosed.lowerSnoc,R5TRClosed.lowerColSnoc,forest_snoc,row_snoc]
      simp only [a.1,a.2,b.2,c.1,List.map_append,List.map_cons,List.map_nil,lowered,and_self]

section
variable {N : Type} [LinearOrder N] [Zero N] {P : ℕ → N → N → Prop} (B : RawModel P)

abbrev normalized (H a : N) := program pr_norm B (B.pair (program pr_number B a) H)

def Down (H a i k : N) :=
  let x := raw B H i
  let y := raw B (normalized B H a) i
  let m := sub B k (program pr_number B a)
  (x = B.zero → y = B.zero) ∧ (x = B.S B.zero → y = B.S B.zero) ∧
  (x = B.S (B.S k) → ¬k < owner B a → y = B.S (B.S m) ∧ ¬m < owner B B.zero ∧
    program Frozen.pr_diff B (B.pair k (owner B a)) = program Frozen.pr_diff B (B.pair m (owner B B.zero)))
end

include facts in
theorem down (H a i k : M.N) : Down R H a i k := by
  have t := transfer facts R (P:=fun B z => Down B (B.left (B.left z)) (B.right (B.left z))
      (B.left (B.right z)) (B.right (B.right z))) (by unfold Down; dsimp only; track_pr) (by
      intro z
      unfold Down normalized raw owner sub
      action_std
      rw [(mappedDown ..).1]
      simp only [List.getElem?_map]
      generalize ((tapes _).1[(_ : ℕ)]?) = o
      cases o with
      | none => simp
      | some j => cases j with
        | zero => simp [lowered]
        | succ j => cases j with
          | zero => simp [lowered]
          | succ j => simp [lowered]; intros; rw [show number ([],0) = 0 from rfl]; omega) (R.pair (R.pair H a) (R.pair i k))
  simp only [R.left_pair,R.right_pair] at t
  exact t

include f facts in
theorem loweredLetter (h : D.Whole R p a H u) (g : D.Whole R q R.zero (normalized R H a) v)
    (support : ∀ k, raw R H i = R.S (R.S k) → ¬k < owner R a) : G.col u i = G.col v i := by
  rcases view R (raw R H i) with e|⟨n,e⟩
  · rw [R5TRLastWord.close f h e,R5TRLastWord.close f g ((down facts H a i i).1 e)]
  rcases view R n with rfl|⟨k,rfl⟩
  · rw [R5TRLastWord.start f h e,R5TRLastWord.start f g ((down facts H a i i).2.1 e)]
  obtain ⟨t,l,d⟩ := (down facts H a i k).2.2 e (support k e)
  rw [(exactRead f facts h).2 k e,(exactRead f facts g).2 _ t]
  unfold R5TRNeighbors.label field
  rw [if_neg (support k e),if_neg l,d]

include f facts in
theorem before (u' : D.Whole R p R.zero H u) (v' : D.Whole R p R.zero J v)
    (w : D.Lt u v) : Before R H J := by
  obtain ⟨d,e⟩ := w
  have eq (n) (w : raw R J n = raw R H n) : G.col u n = G.col v n :=
    R5TRLastWord.rawEq f u' v' w.symm
  by_contra no
  rcases ((R5TRRegistration.laws R facts H J d).2.2.resolve_left no) with same|lt
  · exact different u' e (eq _ (by rw [same]))
  obtain ⟨t,pre,b⟩ := discrepancy facts lt
  rcases le_or_gt t d with v₁|v₁
  · apply impossible u' v' e v₁
    refine rawStrict f facts v' u' ?_ b
    intro _ k b _ _ low high
    have z : program pr_number R R.zero = R.zero :=
      transfer facts R (P:=fun B _ => program pr_number B B.zero = B.zero) (by track_pr)
        (by intro _; action_std; simp; rfl) R.zero
    rw [owner,z,R.s,R.M.lt_next_iff,R.z] at high
    exact ((R.M.zero k).not_gt (low.trans_le high)).elim
  exact different u' e (eq _ (pre _ v₁))
end
end R5TRRestore
