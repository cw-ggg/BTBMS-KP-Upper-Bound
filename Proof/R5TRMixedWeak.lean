import R5TRMixedPhysical
import R5TRMixedProbe
import R5TRMixedGeometry
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRMixed
open R5TRNeighbors
open R5TRLastWord (trunk)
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

theorem oldOrdered (facts : Facts M) (chart : Chart G (axis W) (Update f) F)
    (written : Written G (axis W) F (mother G s a p)) (src : program pr_column R (R.pair (f.p.stateAt s) a) = R.S k)
    (eq : H = trunk R (f.p.stateAt s) a)
    (h : R.S i < count R a H) :
    OldOrder (frozen W f facts) R (mother G s a p) a (piece R a H (R.S i)) (shifted R a H i) := by
  obtain ⟨tag,mem,edge⟩ := written
  obtain ⟨_,L,U,A,log,eqm⟩ := chartRegistered chart mem edge
  obtain ⟨rfl,rfl,rfl⟩ := motherInj eqm
  intro t x y left right lt old
  have small : i < R.S i := by rw [R.s]; exact R.M.lt_next _
  obtain ⟨u,l,e,_⟩ := oldIndex facts (R5TRSibling.chain log) src (.inl eq) (sourcePiece facts h left) (lt.trans old)
  obtain ⟨v,r,g,_⟩ := oldIndex facts (R5TRSibling.chain log) src (.inl eq) (sourcePiece facts (small.trans h) (unshift facts old right)) old
  rw [e,g,atName facts chart mem edge log l,atName facts chart mem edge log r]
  have a := R5TRBooks.sorted chart tag mem _ _ _ _ edge
  apply (a v r).2.2 u
  rw [e,g,owner,owner,R.s] at lt
  have less := (R.M.next _ _).mp (R.M.lt_next_iff.mp lt)
  rcases lt_trichotomy u v with w|rfl|w
  · exact w
  · exact (lt_irrefl _ less).elim
  exact (less.not_ge ((log.record facts).increasing facts _ _ w l.le).le).elim

theorem weakAt (facts : Facts M) (src : Rooted f a H) (lt : R.S i < count R a H)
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
  have down : ¬Before R (shifted R a H i) (piece R a H (R.S i)) := by
    obtain ⟨s,c,r,rfl⟩ := src
    exact physical (f:=f) facts r i lt
  rcases ((R5TRRegistration.laws R facts (shifted R a H i) (piece R a H (R.S i)) i).2.2.resolve_left
    down) with same|before
  · exact different h e (eq _ (by rw [same]))
  obtain ⟨t,pre,b⟩ := discrepancy facts before
  rcases le_or_gt t d with v'|v'
  · exact impossible h g e v' (rawStrict f facts g h ord b)
  exact different h e (eq _ (pre _ v'))

end
end R5TRMixed
