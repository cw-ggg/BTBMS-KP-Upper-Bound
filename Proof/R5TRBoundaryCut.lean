import R5TRBoundaryKeys
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 4000
namespace R5TRBoundary
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame R5TRReadback
open R5TRAssembly R5TRHigher R5TRHigher.Join R5TRBooks R5TRRegistration R5TRPropagate
open R5TRFibres R5TRPrice R5TRTrack R5TRAdvance
open R5TRCursor (Seen Made)
open R5TRSplit (owner)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {s : Stage G} {u : Program.State a s} {c : Codes G} {n : ℕ}
  {x y e g r t v w q tok b : M.R} {l X Y i j H J k N : M.N}
local notation "pg" => u.r.p
local notation "cut" => u.r.p.cursor.atCut
local notation "dist" => R5TRTrack.sub R (program pr_number R X) (program pr_number R Y)
local notation "go" => scan R (owner R Y) dist (col f x) (col f y) N

theorem past (h : (pg).XAt r x) (ht : (pg).axis.has t) (p : Seen (pg).axis t r) : (pg).XAt t x := by
  rcases p with rfl|lt
  · exact h
  exact (u.r.sound.prev _ ht _ (h.2 _ ht lt)).1

theorem adjScan (m : Made a n s u c) (adj : Adj (pg).axis t r)
    (hx : (pg).XAt r x) (hy : (pg).XAt r y) (anc : Ancestor f x y)
    (ex : G.col x G.zero = mother G l X e) (ey : G.col y G.zero = mother G l Y g)
    (lt : cut t x < N) (hi : N ≤ R5TRCursor.endAt f n x) :
    go (cut t x) (cut t y) = go (cut r x) (cut r y) := by
  let α := last G
  have cl := u.r.clock c α (m.prefixes α)
  have ink := R5TRDictionary.ink m α
  have hr := adj.2.1
  have pre : (u.r.run c α).Prev t r := ⟨adj.1,adj.2.2⟩
  have dx := (u.r.dom c α _ _).mpr hx
  have dy := (u.r.dom c α _ _).mpr hy
  have tx := (u.r.dom c α _ _).mpr (past hx adj.1 (.inr adj.2.2.1))
  have ty := (u.r.dom c α _ _).mpr (past hy adj.1 (.inr adj.2.2.1))
  have adv {z} (a₁ : (pg).XAt r z) (u' : (u.r.run c α).X (a.B α) t z) :
      cut r z = cut t z ∨ cut r z = R.S (cut t z) :=
    (Run.advance cl hr pre ((u.r.dom c α _ _).mpr a₁) u').imp_right And.left
  have inc {z} (h : cut r z = R.S (cut t z)) : cut t z < cut r z := by
    rw [h,R.s]; exact R.M.lt_next _
  obtain ⟨p,H,sx⟩ := R5TRCursor.slotBelow facts (lt.trans_le hi)
  have stepAt (v) := step R facts (owner R Y) dist (col f x) (col f y) N (cut t x) (cut t y)
    (R.pair p H) v lt sx
  rcases R5TRTrack.view R (R5TRPropagate.entry R (col f y) (cut t y)) with z|⟨d,h⟩
  · have eq : cut r y = cut t y := by
      refine (adv hy ty).resolve_right fun w => ?_
      obtain ⟨k,J,y⟩ := R5TRCursor.slotBelow facts ((inc w).trans_le (m.tracks.range _ _ hr hy).2)
      rw [y,←f.p.succ,←f.p.zero] at z
      exact G.ar.succ_ne _ z
    rw [eq]
    rcases adv hx tx with w|w
    · rw [w]
    rw [w]; exact (stepAt R.zero).1 z
  have sy : R5TRPropagate.entry R (col f y) (cut t y) = R.S (R.pair (R.left d) (R.right d)) := by
    rwa [R.pair_unpair]
  have tri := reflectKeys anc (u.r.sound.source _ hx.1) (u.r.sound.source _ hy.1) ex ey sx sy
  have move := (stepAt _).2 sy
  simp only [R.right_pair] at move
  rcases adv hx tx with ax|ax <;> rcases adv hy ty with ay|ay <;> rw [ax,ay]
  · exact move.2.2 (tri.2.2 (Run.mixed cl ink hr pre dy ty dx sy sx (inc ay) ax))
  · exact move.1 (tri.1 (Run.mixed cl ink hr pre dx tx dy sx sy (inc ax) ay))
  obtain ⟨_,cx,_,hx',_,px⟩ := Run.pushes cl ink hr pre dx tx sx (inc ax)
  obtain ⟨_,cy,_,hy',_,py⟩ := Run.pushes cl ink hr pre dy ty sy (inc ay)
  exact move.2.1 (tri.2.1 (cx.symm.trans ((congrArg (R5TRDictionary.decode a n)
    (lastKey ink.least hx' hy' px py)).trans cy)))
end
end R5TRBoundary
