import R5TRNeighborsFrozen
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

variable {f} {tok : M.R}

theorem neighbors (facts : Facts M) (chart : Chart G (axis W) (Update f) F)
    (r : ∀ i, (T f D (axisPaid W) F n).Offer (G.col q i)) :
    Neighbors f (frozen W f facts) q := by
  intro z s a j d k H i x y eq src lt left right
  have written : Written G (axis W) F (Rows.mother G (G.col q z)) := by
    obtain ⟨p,b,t,h,e⟩ := r z
    rw [e,(Rows.fields _ _ _).2]
    exact (written_iff G (axisPaid W) F p).mp h.1
  have u : Rows.mother G (G.col q z) = mother G s a d := by
    rw [eq,name,(Rows.fields _ _ _).2]
  rw [u] at written left right
  exact weakAt facts src lt (oldOrdered facts chart written src lt) left right

def actualLists (facts : Facts M) (chart : Chart G (axis W) (Update f) F)
    (w : HasW G) (r : Presentation (T f (frozen W f facts) (axisPaid W) F n) q)
    (u : G.edge (tokens W F) q tok) :
    (children f (frozen W f facts) W F q tok w).Lists (T f (frozen W f facts) (axisPaid W) F n) q :=
  R5TRSplit.lists facts chart w r u (neighbors facts chart r.1) (align facts r.1)

theorem failure (facts : Facts M) (chart : Chart G (axis W) (Update f) F)
    (w : HasW G) (r : (T f (frozen W f facts) (axisPaid W) F n).Request q)
    (u : G.edge (tokens W F) q tok) :
    let L := children f (frozen W f facts) W F q tok w
    ¬InternalWF M L.alphabet.has L.alphabet.lt :=
  Letters.failure _ r (actualLists facts chart w ⟨r.1.1,r.2⟩ u)
end
end R5TRNeighbors
