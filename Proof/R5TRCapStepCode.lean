import R5TRCapStepPoint
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 3600
namespace R5TRCapStep
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRNest R5TRAlignment
open R5UpperKernel (weak_test)
open R5TRPropagate (limit)
open R4Validity (enc)
open TBMS.Native (Expr)
noncomputable section
open R5TRPhysicalCover R5TRLastWord R5TRSplit R5TRReadback
open R5TRNeighbors (raised)
open R5TRPropagate (zeros)

theorem pr_depth : Primrec (fun a : Addr => a.1.length) := Primrec.list_length.comp Primrec.fst

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

abbrev atPhase (K a j n : N) :=
  let T := sub R (exec R R.zero K n) (R.S R.zero)
  let C := sub R (program pr_column R (R.pair T a)) (R.S R.zero)
  cutRoot R C j R.zero

abbrev depth (r a : N) := sub R (program pr_depth R r) (program pr_depth R a)

abbrev choiceAt (X V S T dep : N) :=
  program pr_select R (R.pair X (R.pair V (R.pair S (R.pair T dep))))

def Verdict (X V S T P Q dep a d i b : N) :=
  let z := choiceAt R X V S T dep
  let l := program pr_size R z
  let x := raw R P (R.S i)
  let y := raw R Q (add R l i)
  Fits R X V z ∧
  (¬raw R S i = R.zero → raw R V i = raw R S i) ∧
  (i < l → raw R V i = raw R Q i) ∧
  (x = R.zero → y = R.zero) ∧ (x = R.S R.zero → y = R.S R.zero) ∧
  (x = R.S (R.S b) → y = R.S (R.S (R5TRTrack.shift R (owner R a) d b)))

abbrev tipCode (x r c k l : N) :=
  cutRoot R c k (part R (levelAt R x r) (R.S (R.right r)) l)

def CheckAt (x r a c C h k j l B m i b : N) :=
  let K := capped R x r k a
  let P := atPhase R K a j
  let X := tipCode R x r c k l
  let V := cutRoot R C j B
  let d := sub R (program pr_number R r) (program pr_number R a)
  program pr_column R (R.pair x r) = R.S c → program pr_column R (R.pair x a) = R.S C →
  InHeight R (R.pair a h) r → R.zero < k → ¬limit R c < k → ¬h < j →
  ((j = k ∧ ¬limit R C < k) ∨ (j = limit R C ∧ limit R C < k)) →
    Verdict R X V (P R.zero) (P (R.S R.zero)) (P m) (P (R.S m)) (depth R r a) a d i b
end

open TBMSY.BTBMS.NER.Raw (fs)

theorem phaseU (K a j n : ℕ) :
    (tapes (atPhase U K a j n)).1 = phaseWord (ofNat Expr K) (ofNat Addr a) j n := by
  unfold atPhase cutRoot sub exec
  action_std
  change tapeOf (spliceRoot (ofNat TBMS.Native.Column
    (encode (column (ofNat Expr (encode (fs (ofNat Expr K) n) - 1)) (ofNat Addr a)) - 1)) j .nil) = _
  unfold phaseWord
  cases fs (ofNat Expr K) n with
  | none =>
    have nil : (BTBMS.Tree.empty : BTBMS.Forest).colAt (address (ofNat Addr a)) = none := by
      cases e : (BTBMS.Tree.empty : BTBMS.Forest).colAt (address (ofNat Addr a)) with
      | none => rfl
      | some C => exact (nonempty e rfl).elim
    rw [encode_none,Nat.zero_sub,expr_zero]
    have c := column_enc BTBMS.Tree.empty (ofNat Addr a)
    rw [R4Validity.enc_empty,nil,Option.map_none] at c
    rw [c,encode_none,Nat.zero_sub,col_zero]; rfl
  | some E =>
    rw [encode_some,Nat.succ_sub_one,ofNat_encode,Option.bind_some]
    cases column E (ofNat Addr a) with
    | none => rw [encode_none,Nat.zero_sub,col_zero]; rfl
    | some c => rw [encode_some,Nat.succ_sub_one,ofNat_encode]; rfl

theorem verdictU (X V S T P Q dep a d i b : ℕ) (A : ℕ → List ℕ) (m : ℕ)
    (st : (tapes S).1 = A 0) (one : (tapes T).1 = A 1)
    (p : (tapes P).1 = A m) (q : (tapes Q).1 = A (m+1))
    (t : Trace (tapes X).1 (tapes V).1 A (number (ofNat Addr a)) d dep) (pos : 0 < dep) :
    Verdict U X V S T P Q dep a d i b := by
  unfold Verdict choiceAt Fits raw add R5TRTrack.shift owner
  action_std
  simp only [st,one,p,q,encode_injective.eq_iff]
  obtain ⟨eq,init,left,right⟩ := point t pos m i
  unfold token at right
  refine ⟨eq,init,left,?_,?_,?_⟩ <;> intro g <;> rw [right,g] <;> rfl

theorem checkU {E : BTBMS.Forest} (v : BTBMS.IsStd E) (r a c C h k j l B m i b : ℕ) :
    CheckAt U (encode (enc E)) r a c C h k j l B m i b := by
  intro src dst inc pos z le idx
  unfold InHeight at inc
  unfold limit at z idx
  simp only [program_std,pair_std,prod_std,zero_std,succ_std,ofNat_encode,ofNat_nat,encode_nat,
    encode_injective.eq_iff,some_iff] at src dst inc pos z le idx
  have jEq : j = min k (zeros (ofNat TBMS.Native.Column C).entries) := by
    rcases idx with ⟨eq,t⟩|⟨eq,t⟩ <;> omega
  subst j
  have tr := traceStd v src dst inc pos (not_lt.mp z) (not_lt.mp le) l (ofNat Expr B)
  apply verdictU _ _ _ _ _ _ _ _ _ _ _ _ m (phaseU ..) (phaseU ..) (phaseU ..) (phaseU ..)
  · unfold tipCode cutRoot part levelAt capped depth sub
    action_std
    have rr : (ofNat Addr r).2 = U.right r := by rw [unpair (α:=Route) (β:=ℕ),ofNat_nat]
    rw [←rr]
    exact tr
  unfold depth sub
  action_std
  obtain ⟨u,eq⟩ := List.prefix_iff_eq_take.mpr inc
  have b := congrArg List.length eq
  simp only [heightPath,List.length_append,List.length_singleton] at b
  omega
end
end R5TRCapStep
