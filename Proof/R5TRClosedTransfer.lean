import R5TRClosedNative
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosed
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRAlignment.Frame R5TRRegistration R5TRClock
open R5TRSplit (startAt total part)
open R5TRLastWord (trunk)
open R5UpperKernel (weakIndex weak_test)
open R4Validity (enc)
open TBMS.Native (Expr ExprLt)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section

theorem pr_norm : Primrec (fun z : ℕ × Expr => lower z.1 z.2) := pr_lower.comp Primrec.fst Primrec.snd

section
variable {N : Type} [LinearOrder N] [Zero N] {P : ℕ → N → N → Prop} (R : RawModel P)

abbrev totalAt (x : N) := total R R.zero x
abbrev atRank (x i : N) := startAt R R.zero x i
abbrev addr (x i : N) := R.pair R.zero (atRank R x i)
abbrev suffix (x i : N) := part R x (atRank R x i) (R5TRSplit.width R x)
abbrev key (x a : N) := program pr_norm R (R.pair (program pr_number R a) (trunk R x a))
abbrev digit (x i : N) := key R x (addr R x i)

def ValidRow (x i : N) := atRank R x R.zero = R.zero ∧ suffix R x R.zero = x ∧
    (i < totalAt R x → program pr_column R (R.pair x (addr R x i)) = R.S R.zero ∧
      program pr_cut R R.zero = R.zero) ∧
    (R.S i < totalAt R x → ¬ Before R (digit R x i) (digit R x (R.S i)))

def Compare (x y i : N) := atRank R x i = atRank R y i ∧ Before R (suffix R x i) (suffix R y i)

def Rule (x y i : N) := Compare R x y i → i < totalAt R y ∧
    (i < totalAt R x → Before R (digit R x i) (digit R y i) ∨
      digit R x i = digit R y i ∧ Compare R x y (R.S i))
end
variable {E F : BTBMS.Forest} {i : ℕ}

theorem atStd (E : BTBMS.Forest) (i) : atRank U (encode (enc E)) i = loc E i := by
  unfold atRank startAt; action_std

theorem totalStd (E : BTBMS.Forest) : totalAt U (encode (enc E)) = size E := by
  unfold totalAt total; action_std

theorem suffixStd (E : BTBMS.Forest) (i) : suffix U (encode (enc E)) i = encode (enc (rest E i)) := by
  rw [suffix,atStd]
  unfold part R5TRSplit.width
  action_std
  rw [R5TRSplit.portion,List.take_length,R4Validity.columns,rest,R4Validity.enc_node,List.map_drop]

theorem beforeStd (E F : BTBMS.Forest) : Before U (encode (enc E)) (encode (enc F)) ↔ E < F := by
  unfold Before; track_std
  rw [encode_injective.eq_iff]; exact R4Validity.lt_iff _ _

theorem digitStd (v : BTBMS.Scan.InL E) (h : i < size E) :
    digit U (encode (enc E)) i = encode (enc (block E i)) := by
  rw [digit,addr,atStd]
  unfold key R5TRLastWord.trunk R5TRLastWord.untilAt R5TRLastWord.levelAt R5TRSplit.parentAt R5TRSplit.readCol part
  action_std
  rw [show U.right (Nat.pair 0 (loc E i)) = loc E i from U.right_pair _ _]
  rw [show number ([],loc E i) = loc E i from numTop _]
  change encode (lower (loc E i) (R5TRSplit.portion (enc E) (loc E i+1) (R5TRLastWord.boundary (enc E) (loc E i) (R5TRSplit.lead (R5TRSplit.source (enc E) (loc E i)))))) = _
  rw [cutAt h,blockRead v h]

theorem validStd (v : BTBMS.IsStd E) (i : ℕ) : ValidRow U (encode (enc E)) i := by
  have d := BTBMS.Closure.std_inL v
  unfold ValidRow
  rw [zero_std,succ_std,totalStd,atStd,suffixStd,beginAt d]
  refine ⟨rfl,?_,?_,?_⟩
  · rw [rest,beginAt d,List.drop_zero]; cases E; rfl
  · intro b
    rw [addr,atStd]
    action_std
    rw [column_enc]
    change encode ((E.colAt (top (loc E i))).map R4Validity.col) = _ ∧ _
    rw [topCol,idle b,cut_drop]; exact ⟨rfl,rfl⟩
  intro b
  have a := Nat.lt_of_succ_lt b
  rw [digitStd d a,digitStd d b,beforeStd]
  exact weakNorm v (R5TRSplit.increasing a (Nat.lt_succ_self _)) (idle a) (idle b) (nonempty E i)
    (R5TRSplit.increasing b (Nat.lt_succ_self _)) (nonempty E _)

theorem ruleStd (v : BTBMS.Scan.InL E) (w : BTBMS.Scan.InL F) (i : ℕ) :
    Rule U (encode (enc E)) (encode (enc F)) i := by
  simp only [Rule,Compare,atStd,suffixStd,totalStd,beforeStd,succ_std]
  rintro ⟨e,g⟩
  obtain ⟨y,h⟩ := shrink v w e g
  refine ⟨y,fun x => ?_⟩
  rw [digitStd v x,digitStd w y,beforeStd,encode_injective.eq_iff,R4Validity.enc_injective.eq_iff]
  exact h x

variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {x y : M.N}

theorem validRow (facts : Facts M) (v : Valid R x) (i : M.N) : ValidRow R x i := by
  obtain ⟨a,u,rfl⟩ := v
  have t := transfer facts R (P:=fun {_} [_] [_] {P} B z =>
    P weakIndex (B.left z) (B.left z) → ValidRow B (program state_pr B (B.left z)) (B.right z)) (by
      refine (Raw.PR.id.left.rel Raw.PR.id.left weak_test.1).imp ?_
      unfold ValidRow Before
      track_pr) (by
      intro z
      simp only [weakIndex,weak_test.exact]
      rintro ⟨E,_,g,_,_⟩
      rw [program_std,ofNat_nat,encode_nat,readState g]
      exact validStd ((R4Forest.Histories.represented _).mpr ⟨_,g⟩) _) (R.pair a i)
  simp only [R.left_pair,R.right_pair] at t
  exact t u

theorem descent (facts : Facts M) (v : Valid R x) (w : Valid R y) (i : M.N) : Rule R x y i := by
  obtain ⟨a,u,rfl⟩ := v
  obtain ⟨b,d,rfl⟩ := w
  have t := transfer facts R (P:=fun {_} [_] [_] {P} B z =>
    P weakIndex (B.left z) (B.left z) → P weakIndex (B.left (B.right z)) (B.left (B.right z)) →
    Rule B (program state_pr B (B.left z)) (program state_pr B (B.left (B.right z))) (B.right (B.right z))) (by
      refine (Raw.PR.id.left.rel Raw.PR.id.left weak_test.1).imp
        ((Raw.PR.id.right.left.rel Raw.PR.id.right.left weak_test.1).imp ?_)
      unfold Rule Compare Before
      track_pr) (by
      intro z
      simp only [weakIndex,weak_test.exact]
      rintro ⟨E,_,g,_,_⟩ ⟨F,_,e,_,_⟩
      simp only [program_std,ofNat_nat,encode_nat,readState g,readState e]
      exact ruleStd (BTBMS.Closure.std_inL ((R4Forest.Histories.represented _).mpr ⟨_,g⟩))
        (BTBMS.Closure.std_inL ((R4Forest.Histories.represented _).mpr ⟨_,e⟩)) _) (R.pair a (R.pair b i))
  simp only [R.left_pair,R.right_pair] at t
  exact t u d
end
end R5TRClosed
