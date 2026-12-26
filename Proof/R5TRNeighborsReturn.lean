import R5TRNeighborsPool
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

variable {f} {A tag : M.R} {L U : M.N}
open R5TRPropagate (event limit)
open R5TRBooks (writtenTag domainAt firstBefore)

def oldSymbol (G : Ground M) (γ : M.R) := embed G (embed G (G.pair (G.numeral G.zero) γ))

/-- A root which is neither a single naked slot nor a fresh return has
an actual second slot. Recover the old link from its fourth symbol. -/
theorem rootResponse (facts : Facts M) (chart : Chart G (axis W) (Update f) F)
    (mem : (axis W).has tag)
    (e : G.edge F tag (mother G s (R.M.atIndex U L) (data G L U A)))
    (src : f.At s (R.M.atIndex U L) j k H)
    (lt : i < count R (R.M.atIndex U L) H)
    (key : Key (frozen W f facts) R (mother G s (R.M.atIndex U L) (data G L U A))
      (R.M.atIndex U L) H (root R (R.M.atIndex U L) H i) (root R (R.M.atIndex U L) H (R.S i)) y)
    (past : ¬ Current G (price G y)) (nonend : G.col y (three R) ≠ stop G) :
    let a := R.M.atIndex U L
    let b := addrAt R a j H i
    ∃ r J, r < L ∧ G.col y (three R) = oldSymbol G (G.col A r) ∧
      f.At s b (R.S R.zero) (owner R (R.M.atIndex U r)) J ∧ Step f s (R.M.atIndex U r) b := by
  let a := R.M.atIndex U L
  let b := addrAt R a j H i
  let c := body R a H i
  obtain ⟨_,col,d,_,res,le⟩ := rootAt facts src lt
  have start := (laws R facts _ _ _ (R.S i)).1 lt
  have pos := start.2.2 (by rw [R.s]; exact R.M.lt_next _)
  have h := frontAt R facts _ _ _ _ pos (not_lt.mpr (bounds facts lt).2) start.2.1
  have empty : top R c = R.zero := by
    by_contra ne
    exact past ((isCurrent f y).mpr (.inl (rawOne f facts key (h.1 ne))))
  have ne : program pr_cut R c ≠ R.zero := fun a => nonend (rawZero f facts key ((h.2 empty).2.1 a))
  have read := (h.2 empty).2.2 ne
  have less : R.left (answer R c) < owner R a := (not_lt.mp le).lt_of_ne (fun eq =>
    past ((isCurrent f y).mpr (.inr (((rawParent f facts key read).resolve_right le).mpr eq))))
  have log := unpack f ((table_iff f _).mpr (chartRegistered chart mem e))
  obtain ⟨r,l,u,resolve⟩ := oldIndex facts log src (sourcePiece facts lt read) less
  have cmp := (log.record facts).increasing facts _ _ l le_rfl
  have back := (collapse R facts _ _ _ _ res cmp).symm.trans resolve
  have cut := d.2.2.2.resolve_left (fun bad => ne bad.1)
  have first : program pr_first R (program pr_cut R c) =
      R.S (R.pair (owner R (R.M.atIndex U r)) (R.right (answer R c))) := by
    rw [←u,R.pair_unpair]; exact cut
  refine ⟨r,R.right (answer R c),l,?_,?_,c,_,col,first,back⟩
  · rw [pigmentAt f facts (key _) read,tint,if_pos less,u,atName facts chart mem e log l]; rfl
  have addr := slot_of_column R facts col (program pr_skip R c)
  rw [←(firstLaw R facts _).2.2.2,first] at addr
  rw [←d.2.2.1 empty]
  exact addr
end
end R5TRNeighbors
