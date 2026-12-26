import R5TRSplitHeads
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRSplit
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window limit)
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {W : Window G} {F : M.F} {D : Frozen G} {n : ℕ}
  {s a j k H i : M.N} {d x q tok : M.R}

abbrev root (R : RawModel M.pred) (a H i : M.N) := startAt R (owner R a) H i
abbrev body (R : RawModel M.pred) (a H i : M.N) := readCol R H (root R a H i)
abbrev addrAt (R : RawModel M.pred) (a j H i : M.N) := child R a j (root R a H i)

/-- Split the top level at every return of the first parent to the host. -/
theorem partition (facts : Facts M) (src : f.At s a j k H) (t : M.N) (l : t < width R H) :
    ∃! i, Inside R (owner R a) H i t := cover facts (f.p.valid s) src l

theorem interior (facts : Facts M) (src : f.At s a j k H) {t : M.N}
    (u : Inside R (owner R a) H i t) (p : root R a H i < t) : owner R a < parentAt R H t := by
  have h : t < width R H := by
    have g := laws R facts (owner R a) H (R.S i) t
    by_cases e : R.S i < total R (owner R a) H
    · exact u.2.2.trans (g.1 e).1
    exact u.2.2.trans_eq (g.2.1 e)
  exact lt_of_le_of_ne (not_lt.mp (nativeAt R facts (f.p.valid s) src h).2)
    (Ne.symm ((laws R facts _ _ _ _).2.2 p u.2.2))

theorem rootAt (facts : Facts M) (src : f.At s a j k H) (h : i < total R (owner R a) H) :
    let c := body R a H i
    let b := addrAt R a j H i
    InHeight R (R.pair a j) b ∧ program pr_column R (R.pair (f.p.stateAt s) b) = R.S c ∧
    Head R c (owner R a) ∧ f.At s b R.zero (owner R a) (top R c) ∧
    program pr_resolve R (R.pair b (program pr_number R a)) = R.S a ∧
    ¬owner R a < R.left (answer R c) := by
  obtain ⟨l,e,_⟩ := (laws R facts _ _ _ i).1 h
  obtain ⟨inside,col⟩ := realCol R facts src l
  have d := head R facts e
  have bound := bounded R facts (f.p.valid s) col
  refine ⟨inside,col,d,?_,host R facts _ _ _ inside,?_⟩
  · unfold At cell
    rw [slot_of_column R facts col]
    exact d.1
  exact fun lt => bound (lt_of_eq_of_lt e lt)

/-- Closed singleton, older answer after a naked head, or the current
mother. In the last case the witness includes the actual new write. -/
theorem classify (facts : Facts M) (chart : Chart G (axis W) (Update f) F)
    (u : G.edge (tokens W F) q tok) {z : M.N}
    (present : (T f D (axisPaid W) F n).Offer (G.col q z))
    (eq : G.col q z = G.pair x (name G s a j d)) (src : f.At s a j k H)
    (h : i < total R (owner R a) H) :
    let c := body R a H i
    let b := addrAt R a j H i
    (top R c = R.zero ∧ program pr_count R c = R.S R.zero ∧ Closed f s b) ∨
    (top R c = R.zero ∧ ∃ v, Link R (f.p.stateAt s) b v ∧
      program pr_number R v < program pr_number R a ∧
      program pr_first R (program pr_cut R c) = R.S (answer R c) ∧
      R.left (answer R c) = owner R v) ∨
    (Link R (f.p.stateAt s) b a ∧ R.left (answer R c) = owner R a ∧
      ∃ e, G.edge F (stamp G (G.pair q tok)) (mother G s b e) ∧
        Origin f (issued W F f) q tok (name G s b (limit R c) e)) := by
  obtain ⟨inside,col,r,_,resolve,le⟩ := rootAt facts src h
  let c := body R a H i
  rcases r.2.2.2 with ⟨v,l,p⟩|v
  · exact .inl ⟨p,l,c,col,v⟩
  have e : program pr_first R (program pr_cut R c) =
      R.S (R.pair (R.left (answer R c)) (R.right (answer R c))) := by rw [R.pair_unpair]; exact v
  rcases (not_lt.mp le).eq_or_lt with same|old
  · rw [same] at e
    have link := (step_iff f facts _ _ _).mp ⟨_,_,col,e,resolve⟩
    obtain ⟨y,w,o,_⟩ := issue facts chart u present eq inside link col
    exact .inr (.inr ⟨link,same,y,w,o⟩)
  have naked : top R c = R.zero := by
    by_contra nz
    have w : answer R c = R.pair (owner R a) (top R c) := (r.2.1 nz).2
    change R.left (answer R c) < owner R a at old
    rw [w,R.left_pair] at old
    exact lt_irrefl _ old
  obtain ⟨p,_,link,_,w,_⟩ := R5TRTrack.register R facts (f.p.valid s) col e
  rw [w,owner,R.s] at old
  exact .inr (.inl ⟨naked,p,link,(R.M.next _ _).mp (R.M.lt_next_iff.mp old),v,w⟩)

end
end R5TRSplit
