import R5TRNeighborsNative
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
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window)
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) {D : Frozen G}
  {W : Window G} {F : M.F} {p q x y : M.R} {n : ℕ} {i a H b J j l r k s t d z : M.N}

open R5UpperKernel (weakIndex weak_test)
variable {f}

theorem physical (facts : Facts M) (src : f.At s a j k H) (lt : R.S i < count R a H) :
    ¬ Before R (shifted R a H i) (piece R a H (R.S i)) := by
  obtain ⟨b,w,e⟩ := f.p.valid s
  unfold At at src
  rw [←e] at src
  have tr := transfer facts R (P:=fun {_} [_] [_] {P} B z =>
    let t := B.left z
    let u := B.right z
    let a := B.left (B.left u)
    let j := B.right (B.left u)
    let k := B.left (B.left (B.right u))
    let H := B.right (B.left (B.right u))
    let i := B.right (B.right u)
    P weakIndex t t → cell B (program state_pr B t) a j k H → B.S i < count B a H →
      ¬Before B (copy B a (leftEnd B a H i) (rightEnd B a H i) (piece B a H i)) (piece B a H (B.S i))) (by
      dsimp only
      refine (Raw.PR.id.left.rel Raw.PR.id.left weak_test.1).imp ?_
      unfold cell Before
      track_pr) (by
      intro z
      simp only [weakIndex,weak_test.exact]
      unfold cell Before copy pivot piece rightEnd leftEnd count total startAt owner part raiseE add sub
      action_std
      rintro ⟨E,_,g,_,_⟩
      rw [readState g,ofNat_encode,some_iff,prod_std,ofNat_nat]
      intro h l
      exact fun low => decreasing ((R4Forest.Histories.represented _).mpr ⟨_,g⟩) h l
        (encode_injective low)) (R.pair b (R.pair (R.pair a j) (R.pair (R.pair k H) i)))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr w src lt
end
end R5TRNeighbors
