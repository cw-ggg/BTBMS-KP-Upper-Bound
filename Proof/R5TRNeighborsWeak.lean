import R5TRNeighborsOrder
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

variable {f}

theorem weakAt (facts : Facts M) (src : f.At s a j k H) (lt : R.S i < count R a H)
    (ord : OldOrder D R p a (piece R a H (R.S i)) (shifted R a H i))
    (left : Key D R p a H (root R a H i) (root R a H (R.S i)) x)
    (right : Key D R p a H (root R a H (R.S i)) (root R a H (R.S (R.S i))) y) :
    ∀ d, ¬Words.wins G (colors D) x y d := by
  obtain ⟨u,h,_⟩ := D.existsWhole R p a (shifted R a H i)
  obtain ⟨v,g,_⟩ := D.existsWhole R p a (piece R a H (R.S i))
  intro d l
  have e := (atRoot f facts lt left right h g).mp l
  have eq (n) (w : raw R (piece R a H (R.S i)) n = raw R (shifted R a H i) n) : G.col u n = G.col v n := by
    rw [h,g]
    unfold Frozen.letter Ground.pack
    dsimp only
    rw [f.p.pack]
    unfold raw at w
    rw [w]
  rcases ((R5TRRegistration.laws R facts (shifted R a H i) (piece R a H (R.S i)) i).2.2.resolve_left
    (physical facts src lt)) with same|before
  · exact different h e (eq _ (by rw [same]))
  obtain ⟨t,pre,b⟩ := discrepancy facts before
  rcases le_or_gt t d with v'|v'
  · exact impossible h g e v' (rawStrict f facts g h ord b)
  exact different h e (eq _ (pre _ v'))

end
end R5TRNeighbors
