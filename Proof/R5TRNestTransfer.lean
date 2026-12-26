import R5TRNestCode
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
open R5UpperKernel (weak_test weakIndex)
variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}

/-- A witness either detects a bad physical link or identifies the exact
source address. No bounded search over a nonstandard log is assumed. -/
theorem witness (facts : Facts M) {x : M.N} (valid : Valid R x) (D L j k H : M.N) :
    ∃ i, Test R x D L j k H i := by
  obtain ⟨a,u,rfl⟩ := valid
  let t := Raw.PR.id.left.left
  let law := (t.rel t weak_test.1).imp (show Raw.PRPred (fun B z =>
    let d := B.right (B.left z)
    Test B (program state_pr B (B.left (B.left z))) (B.left (B.left d)) (B.right (B.left d))
      (B.left (B.right d)) (B.left (B.right (B.right d)))
      (B.right (B.right (B.right d))) (B.right z)) from by
        dsimp only
        unfold Test LinkAt seekAt idAt ans node
        repeat' first
          | apply Raw.PR.lookup | apply Raw.PRPred.and | apply Raw.PRPred.imp
          | apply Raw.PR.eq | apply Raw.PR.lt | apply program_app
          | apply Raw.PR.pair | apply Raw.PR.succ | apply Raw.PR.left | apply Raw.PR.right
          | exact Raw.PR.zero | exact Raw.PR.id)
  have g := transferEx facts R law (by
    intro y
    simp only [lPair,rPair,weak_test.exact]
    by_cases ok : weak (U.left y) (U.left y)
    · obtain ⟨E,_,he,_,_⟩ := ok
      rw [program_std,ofNat_nat,encode_nat,readState he]
      obtain ⟨i,r⟩ := testStd (BTBMS.Closure.std_inL ((R4Forest.Histories.represented _).mpr ⟨_,he⟩))
        (U.left (U.left (U.right y))) (U.right (U.left (U.right y))) (U.left (U.right (U.right y)))
        (U.left (U.right (U.right (U.right y)))) (U.right (U.right (U.right (U.right y))))
      exact ⟨i,fun _ => r⟩
    exact ⟨0,fun e => (ok e).elim⟩) (R.pair a (R.pair (R.pair D L) (R.pair j (R.pair k H))))
  obtain ⟨i,v⟩ := g
  simp only [R.left_pair,R.right_pair] at v
  exact ⟨i,v u⟩
end
end R5TRNest
