import R5TRAdvanceCoverNative
/- 复用 R5TRCapStepCode 的 Verdict 和 Transfer 的内部编码，检验截帽扫描。 -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 3600
namespace R5TRAdvanceCover
open R5TRCapStep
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

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

/-- 同一原前缀、原位移、实际截帽和后切游标。 -/
def Scans (x r a c k j : N) :=
  program pr_probe R (R.pair (R.pair (capped R x r k a) a)
    (R.pair (R.pair c k) (program pr_number R r))) = R.S j

def CheckAt (x r a c C h k j l B m i b : N) :=
  let K := capped R x r k a
  let P := atPhase R K a j
  let X := tipCode R x r c k l
  let V := cutRoot R C j B
  let d := sub R (program pr_number R r) (program pr_number R a)
  program pr_column R (R.pair x r) = R.S c → program pr_column R (R.pair x a) = R.S C →
  InHeight R (R.pair a h) r → R.zero < k → ¬program pr_count R c < k →
  Scans R x r a c k j → ¬h < j ∧
    Verdict R X V (P R.zero) (P (R.S R.zero)) (P m) (P (R.S m)) (depth R r a) a d i b
end

theorem checkU {E : BTBMS.Forest} (v : BTBMS.IsStd E) (r a c C h k j l B m i b : ℕ) :
    CheckAt U (encode (enc E)) r a c C h k j l B m i b := by
  intro src dst inc pos z ok
  unfold InHeight at inc
  unfold Scans capped at ok
  simp only [program_std,pair_std,prod_std,zero_std,succ_std,ofNat_encode,ofNat_nat,encode_nat,
    encode_injective.eq_iff,some_iff] at src dst inc pos z ok
  obtain ⟨le,tr⟩ := highStd v src dst inc pos (not_lt.mp z) ok l (ofNat Expr B)
  refine ⟨not_lt.mpr le,?_⟩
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

def test : Raw.Pred := fun R z =>
  let u := R.left (R.left z)
  let v := R.right (R.left z)
  let w := R.left (R.right z)
  let y := R.right (R.right z)
  CheckAt R (program state_pr R (R.left (R.left u))) (R.right (R.left u)) (R.left (R.right u)) (R.right (R.right u))
    (R.left (R.left v)) (R.right (R.left v)) (R.left (R.right v)) (R.right (R.right v))
    (R.left (R.left w)) (R.right (R.left w)) (R.right w) (R.left y) (R.right y)

theorem testPR : Raw.PRPred test := by
  unfold test CheckAt Verdict
  dsimp only
  unfold Fits Scans capped
  track_pr

variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}

theorem checkModel (facts : Facts M) {x : M.N} (v : Valid R x) (r a c C h k j l B m i b : M.N) :
    CheckAt R x r a c C h k j l B m i b := by
  obtain ⟨d,u,rfl⟩ := v
  let f := Raw.PR.id.left.left.left.left
  have law := (f.rel f weak_test.1).imp testPR
  have g := transfer facts R law (by
    intro z
    simp only [weak_test.exact]
    rintro ⟨E,_,he,_,_⟩
    unfold test
    dsimp only
    rw [program_std,ofNat_nat,encode_nat,readState he]
    exact checkU ((R4Forest.Histories.represented _).mpr ⟨_,he⟩) _ _ _ _ _ _ _ _ _ _ _ _)
    (R.pair (R.pair (R.pair (R.pair d r) (R.pair a c)) (R.pair (R.pair C h) (R.pair k j)))
      (R.pair (R.pair (R.pair l B) m) (R.pair i b)))
  simp only [test,R.left_pair,R.right_pair] at g
  exact g u

/-- The selected witness uses only stages zero and one. No stage bound
or coverage witness is an input to its construction. -/
theorem highSteps (facts : Facts M) {x r a c C h k j : M.N} (v : Valid R x)
    (src : program pr_column R (R.pair x r) = R.S c)
    (dst : program pr_column R (R.pair x a) = R.S C)
    (inc : InHeight R (R.pair a h) r) (pos : R.zero < k) (z : k ≤ program pr_count R c)
    (ok : Scans R x r a c k j) (l B : M.N) :
    let X := tipCode R x r c k l
    let V := cutRoot R C j B
    let K := capped R x r k a
    let d := sub R (program pr_number R r) (program pr_number R a)
    j ≤ h ∧ ∃ w, Fits R X V w ∧ ∀ n, Steps R K a j d (program pr_size R w) V n := by
  have u (m i b) := checkModel facts v r a c C h k j l B m i b src dst inc pos (not_lt.mpr z) ok
  refine ⟨le_of_not_gt (u R.zero R.zero R.zero).1,?_⟩
  have g (m i b) := (u m i b).2
  refine ⟨_,(g R.zero R.zero R.zero).1,fun _ => ⟨fun i => (g R.zero i R.zero).2.1,?_⟩⟩
  intro m _
  exact ⟨fun i => (g m i R.zero).2.2.1,fun i => ⟨(g m i R.zero).2.2.2.1,
    (g m i R.zero).2.2.2.2.1,fun b => (g m i b).2.2.2.2.2⟩⟩
end
end R5TRAdvanceCover
