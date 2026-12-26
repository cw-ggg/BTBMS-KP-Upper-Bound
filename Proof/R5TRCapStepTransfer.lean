import R5TRCapStepCode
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
  unfold Fits capped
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
theorem steps (facts : Facts M) {x r a c C h k j : M.N} (v : Valid R x)
    (src : program pr_column R (R.pair x r) = R.S c)
    (dst : program pr_column R (R.pair x a) = R.S C)
    (inc : InHeight R (R.pair a h) r) (pos : R.zero < k) (z : k ≤ limit R c)
    (le : j ≤ h) (idx : j = min k (limit R C)) (l B : M.N) :
    let X := tipCode R x r c k l
    let V := cutRoot R C j B
    let K := capped R x r k a
    let d := sub R (program pr_number R r) (program pr_number R a)
    ∃ w, Fits R X V w ∧ ∀ n, Steps R K a j d (program pr_size R w) V n := by
  have g (m i b) := checkModel facts v r a c C h k j l B m i b src dst inc pos (not_lt.mpr z)
    (not_lt.mpr le) (by
      rcases le_or_gt k (limit R C) with t|t
      · exact .inl ⟨idx.trans (min_eq_left t),not_lt.mpr t⟩
      exact .inr ⟨idx.trans (min_eq_right t.le),t⟩)
  refine ⟨_,(g R.zero R.zero R.zero).1,fun _ => ⟨fun i => (g R.zero i R.zero).2.1,?_⟩⟩
  intro m _
  exact ⟨fun i => (g m i R.zero).2.2.1,fun i => ⟨(g m i R.zero).2.2.2.1,
    (g m i R.zero).2.2.2.2.1,fun b => (g m i b).2.2.2.2.2⟩⟩
end
end R5TRCapStep
