import R5TRNeighborsAlign
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TRNeighbors
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open R5TRSplit
open TBMSY.BTBMS.NER (bump)
open TBMSY.BTBMS.NER.Raw (raiseColumn)

def raised (r d : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k+2 => bump r d k + 2

theorem mapped (r d n : ℕ) :
    (tapes (encode (TBMSY.BTBMS.NER.Raw.raise r d (ofNat Expr n)))).1 = (tapes n).1.map (raised r d) ∧
    (tapes (encode (raiseColumn r d (ofNat Column n)))).2 = (tapes n).2.map (raised r d) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp only [expr_zero,col_zero,TBMSY.BTBMS.NER.Raw.raise,raiseColumn,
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
      rw [hx,hc,TBMSY.BTBMS.NER.Raw.raise,raiseColumn,forest_snoc,row_snoc]
      simp only [a.1,a.2,b.2,c.1,List.map_append,List.map_cons,List.map_nil,raised,and_self]

section
variable {N : Type} [LinearOrder N] [Zero N] {P : ℕ → N → N → Prop} (B : RawModel P)
abbrev pivot (a l : N) := B.S (add B (owner B a) l)
abbrev copy (a l r H : N) := raiseE B (pivot B a l) (sub B r l) H

def Displace (a l r H i k : N) :=
  let x := raw B H i
  let y := raw B (copy B a l r H) i
  len B (copy B a l r H) = len B H ∧ (x = B.zero → y = B.zero) ∧
  (x = B.S B.zero → y = B.S B.zero) ∧
  (x = B.S (B.S k) → y = B.S (B.S (shift B (pivot B a l) (sub B r l) k)))
end
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window)
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) {D : Frozen G}
  {W : Window G} {F : M.F} {p q x y : M.R} {n : ℕ} {i a H b J j l r k s t d z : M.N}

theorem displace (facts : Facts M) (a l r H i k : M.N) : Displace R a l r H i k := by
  have tr := transfer facts R (P:=fun B z => Displace B (B.left (B.left z))
      (B.left (B.right (B.left z))) (B.right (B.right (B.left z))) (B.left (B.right z))
      (B.left (B.right (B.right z))) (B.right (B.right (B.right z))))
    (by unfold Displace; dsimp only; track_pr) (by
      intro z
      unfold Displace len raw copy raiseE R5TRTrack.shift
      action_std
      rw [(mapped ..).1]
      simp only [List.length_map,List.getElem?_map]
      generalize ((tapes _).1[(_ : ℕ)]?) = o
      cases o with
      | none => simp
      | some v =>
        simp only [Option.map_some,Option.getD_some]
        exact ⟨trivial,fun h => by rw [h]; rfl,fun h => by rw [h]; rfl,fun h => by rw [h]; rfl⟩)
    (R.pair (R.pair a (R.pair l r)) (R.pair H (R.pair i k)))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr
end
end R5TRNeighbors
