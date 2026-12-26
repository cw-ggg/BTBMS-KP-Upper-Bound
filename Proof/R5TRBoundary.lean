import R5TRBoundaryAxis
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

open scoped R5WCode

/-- For a live target, the residual is the actual suffix. No restriction
on the label, advancement or subsequent survival of the ancestor. -/
theorem residual (m : Made a n s u c) (h : Drop u n q tok t r x b) (live : b ≠ absent G)
    (hy : (pg).XAt r y) (anc : Ancestor f x y)
    (ex : G.col x G.zero = mother G l X e) (ey : G.col y G.zero = mother G l Y g) :
    cursor R (owner R Y) dist (program R5WCode.pr_entries R (col f y))
      (Native.part R (col f x) (cut r x)) = dropRow R (col f y) (cut r y) := by
  obtain ⟨lt,eq⟩ := through m h live hy anc ex ey rfl
  rw [u.r.cursor x,u.r.cursor y] at eq
  have z := endpoints R facts (owner R Y) dist (col f x) (col f y) (cut r x) (cut r y) R.zero
  exact (z.1 (R5TRAdvance.length h).1 lt.not_gt).trans (eq.symm.trans z.2.1)

/-- The test holds at every actual non-bare position of the ancestor. -/
theorem slot (m : Made a n s u c) (h : Drop u n q tok t r x b) (live : b ≠ absent G)
    (hy : (pg).XAt r y) (anc : Ancestor f x y)
    (ex : G.col x G.zero = mother G l X e) (ey : G.col y G.zero = mother G l Y g)
    (lo : limit R (col f y) ≤ k) (hi : k < program pr_count R (col f y)) :
    Native.Fits R (col f x) (cut r x) (col f y) (R.S k) Y X ↔
      (u.r.run c (G.pair q tok)).Stamp (a.B (G.pair q tok)) r y k := by
  have z := endpoints R facts (owner R Y) dist (col f x) (col f y) (cut r x) (cut r y) k
  refine (z.2.2 (residual m h live hy anc ex ey) hi).trans ?_
  rw [(m.prefixes (G.pair q tok)).passed _ _ h.adj.2.1 hy,or_iff_right (not_lt.mpr lo),and_iff_right lo]

theorem boundary : Boundary u n q tok := by
  intro t r x b h live _ z _ _ l L D A j log _ _ X N y e along _ Y d ey c m _ k lo hi _
  have hy := (u.r.sound.prev _ h.adj.2.1 _ along.2.2.1).1
  exact slot m h live hy along.2.1 log.2.1 ey lo hi

theorem matching : Matching u n q tok := R5TRAdvance.matching boundary

theorem locate (tr : (R5TRCursor.program a).Trace n s u) (h : Drop u n q tok t r x b)
    {z : M.R} (src : Used f x (cut t x) q z) (sel : G.edge (pg).marks r z)
    (pick : Chosen G a.P ((pg).row a r b) v) :
    ∃ i, Along a (pg) r b x z (G.col v i) b :=
  locateOfMatch tr h matching src sel pick

theorem sender (tr : (R5TRCursor.program a).Trace n s u)
    (real : a.L = R5TRLastWord.L f a.W facts) (paid : a.P = price f a.W a.F a.w)
    (token : G.edge (tokens a.W a.F) q tok) (fam : Support f (pg) r x (cut t x) q)
    (h : Drop u n q tok t r x b) (pick : Chosen G a.P ((pg).row a r b) v) :
    ∃ z i, Sender u q t r b x z (G.col v i) :=
  senderOfMatch tr real paid token fam matching h pick

theorem tests (tr : (R5TRCursor.program a).Trace n s u)
    (real : a.L = R5TRLastWord.L f a.W facts) (paid : a.P = price f a.W a.F a.w)
    (token : G.edge (tokens a.W a.F) q tok)
    (moms : ∀ i, M.upper (Register.mom G q i) (a.mothersOf s)) (caps : Caps u n q tok) :
    ∃ c, u.r.Tests c (G.pair q tok) s.colors n :=
  testsOfBoundary tr real paid token moms boundary caps

variable {w₀ : HasW G} {sch : RealClock.Scheme G}
local notation "A" => Start.actual f facts w₀ sch

theorem offerTests {u : Program.State A s} (tr : (R5TRCursor.program A).Trace n s u)
    (h : (A).Offers n ((A).mothersOf s) q) (token : G.edge (tokens (A).W (A).F) q tok)
    (caps : Caps u n q tok) : ∃ c, u.r.Tests c (G.pair q tok) s.colors n :=
  offerOfMatch tr h token matching caps

local notation "Q" => Request.allSlots G q

theorem finalTests {u : Program.State A s} (tr : (R5TRCursor.program A).Trace n s u)
    (h : Chosen G (A).P u.r.mothers q) (token : G.edge (tokens (A).W (A).F) Q tok)
    (caps : Caps u n Q tok) : ∃ c, u.r.Tests c (G.pair Q tok) s.colors n :=
  finalOfMatch tr h token matching caps
end
end R5TRBoundary
