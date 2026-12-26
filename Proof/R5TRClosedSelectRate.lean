import R5TRClosedSelectDomain
import R5TRClosedKeys
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosedSelect
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRFibres R5TRNeighbors R5TRAssembly
open R5TRJoined (root rootAt rate closed chosen below_iff Bounds)
open R5TRClosed (record)
open R5TRPropagate (event Register)
open R5TRBooks (domainAt)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {q x y u p b : M.R} {s L D t : M.N} {A : M.R}
open R5TRClosed (pool closedAt firstPool)
open R5TRClosedKeys (addr headCol groupAt)
open R5TRClosedList (Live)
open R5TRPrice (costAt dropAt)
variable {i j k : M.N}

/-- Forget the unused alias fields entry by entry inside the model. -/
theorem projection (a : Start f facts) : ∃ v, ∀ i,
    G.col v i = root G (G.col (chosen a).choose i) := by
  obtain ⟨v,h⟩ := G.of_bits (P:=fun i j => M.lower j (root G (G.col (chosen a).choose i)))
    (fun i j => (num j).mem ((G.col_def (G.col_def
      (G.col_def (Real.const _) (num i)) (Local.Num.const _)) (Local.Num.const _)).pair G (Real.const _)))
  exact ⟨v,fun i => M.real_ext (h i)⟩

def physical (a : Start f facts) := (projection a).choose

theorem atPhysical (a : Start f facts) (i : M.N) :
    G.col (physical a) i = root G (G.col (chosen a).choose i) := (projection a).choose_spec i

theorem descends (a : Start f facts) : Stream G (pool f).has (pool f).lt (physical a) := by
  have h := (chosen a).choose_spec.1.1
  constructor
  · intro i; rw [atPhysical]; exact (h.1 i).1
  intro i; rw [atPhysical,atPhysical]; exact h.2 i

/-- A bad physical tail lifts to a bad tail of padded aliases. -/
theorem liftStream (h : Stream G (pool f).has (pool f).lt q) :
    ∃ v, Stream G (closed f).has (closed f).lt v ∧
      ∀ i, G.col v i = G.pair (G.col q i) (G.numeral G.zero) := by
  obtain ⟨v,t⟩ := G.of_bits (P:=fun i j => M.lower j (G.pair (G.col q i) (G.numeral G.zero)))
    (fun i j => (num j).mem ((G.col_def (Real.const _) (num i)).pair G (Real.const _)))
  have e (i) : G.col v i = G.pair (G.col q i) (G.numeral G.zero) := M.real_ext (t i)
  have edge (i) : G.col (G.col v i) G.zero = G.col q i := (e i) ▸ (R5TRBooks.sides G _ _).1
  have atI (i) : root G (G.col v i) = G.col q i := by
    obtain ⟨_,_,_,eq,_⟩ := h.1 i
    exact (rootAt ((edge i).trans eq)).trans eq.symm
  refine ⟨v,⟨fun i => ⟨(atI i).symm ▸ h.1 i,?_⟩,?_⟩,e⟩
  · obtain ⟨_,_,_,eq,_⟩ := h.1 i
    exact ⟨_,_,_,(edge i).trans eq⟩
  intro i
  change (pool f).lt (root G _) (root G _)
  rw [atI,atI]; exact h.2 i

/-- The old branch for the original mass-minimal aliases, with no change of tie. -/
theorem paidChild (h : Live f (physical a) s t i) (cl : Closed f s (addr f s t i)) :
    GoodAt G (pool f) (record G s (addr f s t i)) := by
  refine ⟨closedAt.mpr cl,?_⟩
  rintro ⟨q,st,start⟩
  obtain ⟨v,d,e⟩ := liftStream st
  have fst : G.col (G.col v G.zero) G.zero = record G s (addr f s t i) := by
    rw [e,start,(R5TRBooks.sides G _ _).1]
  have ch := (chosen a).choose_spec.1
  obtain ⟨j,hj⟩ := h.1.2
  rw [atPhysical] at hj
  obtain ⟨_,_,_,eq⟩ := (ch.1.1 j).2
  obtain ⟨rfl,rfl,_⟩ := motherInj ((rootAt eq).symm.trans hj)
  have lt : (closed f).lt (G.col v G.zero) (G.col (chosen a).choose j) := by
    change (pool f).lt (root G _) (root G _)
    rw [rootAt fst,hj]
    exact R5TRClosedChild.comparison facts h.1.1 h.2 cl
  have price : (rate f a.W).lt (G.col v G.zero) (G.col (chosen a).choose j) := by
    left
    rw [costAt f fst,costAt f eq]
    obtain ⟨_,_,entry,res,_⟩ := R5TRClosed.direct a h.1.1 h.2
    exact dropAt facts (f.p.valid _) entry res
  exact (R5TRPropagate.cheaper ch (d.1 _) lt price (R5TRJoined.pool a.W facts).trans).2 ⟨_,d,rfl⟩
end
end R5TRClosedSelect
