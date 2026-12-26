import R5TRNeighborsGeometry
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

variable {f} {u tok : M.R}

theorem whole (h : (T f D (axisPaid W) F n).Offer u)
    (e : u = G.pair (Rows.key G u) (name G s a j p)) (src : f.At s a j k H) :
    D.Whole R (mother G s a p) a H (Rows.key G u) := by
  obtain ⟨b,l,r,h,rfl⟩ := h
  obtain ⟨_,t,c,q,_,J,rfl,v,_,w⟩ := (R5TRFibres.read f D (axisPaid W) F n _ _ _).mp h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := nameInj (show name G t c l q = name G s a j p from (G.pair_eq e).2)
  have same := congrArg R.right (R.succ_injective (Eq.trans (Eq.symm v) src))
  rw [R.right_pair,R.right_pair] at same
  subst J
  rw [(Rows.fields _ _ _).1]
  exact w

theorem align (facts : Facts M) (r : ∀ i, (T f D (axisPaid W) F n).Offer (G.col q i)) :
    Align f D q := by
  intro v v' _ _ _ _ _ _ _ _ _ _ _ _ _ e e' src dst h
  exact geometry facts src dst (whole (r v) e src) (whole (r v') e' dst) h

def lists (facts : Facts M) (chart : Chart G (axis W) (Update f) F)
    (w : HasW G) (r : Presentation (T f D (axisPaid W) F n) q) (u : G.edge (tokens W F) q tok)
    (adj : Neighbors f D q) :
    (children f D W F q tok w).Lists (T f D (axisPaid W) F n) q :=
  R5TRSplit.lists facts chart w r u adj (align facts r.1)
end
end R5TRNeighbors
