import R5TROldColumnHost
import R5TRCapSliceTransfer

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3200
namespace R5TROldSlice
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRNest
open R5TRPhysicalCover R5TRNeighbors R5TROldColumn
open R5TRLastWord (block)
open R5TRSplit (raw)
open R5TRCapSlice (Pieces terminalCut)
open scoped R5WCode
noncomputable section
variable {M : Model} {G : Ground M} {W : Window G} {F : M.F}
  {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {f : Frame path R} (facts : Facts M)
  {s r a n Y : M.N} {x y q tok u b e g : M.R}
local notation "pos₁" => R5TRBooks.pos f (event G G.zero false)
local notation "X₀" => block f s r (col f x) (pos₁ x)
local notation "Y₀" => block f s a (col f y) (pos₁ y)
local notation "state" => f.p.stateAt s
local notation "cap₀" => capped R state r (R.S R.zero) a
local notation "P" => R5TRPhysicalCover.phase R cap₀ a (pos₁ y)
local notation "dist" => sub R (program pr_number R r) (program pr_number R a)

include facts

theorem firstPos (f : Frame path R) (y : M.R) :
    R5TRBooks.pos f (event G G.zero false) y = program pr_skip R (col f y) := by
  rw [finitePos, Ground.zero, f.p.zero, starts R facts]

/-- At the first cut, the host keeps its actual skip cursor, even when zero.
The cut column has a real second slot, so the cap acts at successor zero. -/
theorem pieces (h : Hosted f x y s r a) (above : Above R state r (R.S R.zero) a n Y) :
    ∃ z d, Pieces R state Y Y₀ (P n) z d := by
  obtain ⟨_,_,_,le,atH,inside⟩ := h.inside
  obtain ⟨_,_,term⟩ := h.term
  rw [firstPos facts] at le ⊢
  exact terminalCut (k:=R.zero) facts h.dst atH le inside term above.1

theorem slice (h : Hosted f x y s r a) (above : Above R state r (R.S R.zero) a n Y) :
    R5TRPhysicalCover.Slice R state Y Y₀ (P n) := by
  obtain ⟨_,_,w⟩ := pieces facts h above
  exact w.slice facts

theorem strict (h : Hosted f x y s r a) (above : Above R state r (R.S R.zero) a n Y) :
    Before R Y₀ (P n) :=
  cancel facts above.2 (slice facts h above) (((R5TRLastWord.measure R facts _ _ _ R.zero).2.2.1).trans
    (openingPhase facts R _ _ _ _).symm)

/-- The original forest discrepancy occurs at an offset of the common prefix.
Its strict inequality survives at the corresponding position of the two blocks. -/
theorem difference (h : Hosted f x y s r a) (above : Above R state r (R.S R.zero) a n Y) :
    ∃ z d i, Pieces R state Y Y₀ (P n) z d ∧
      (∀ j, j < add R (program pr_size R z) i → raw R state j = raw R Y j) ∧
      raw R state (add R (program pr_size R z) i) < raw R Y (add R (program pr_size R z) i) ∧
      raw R Y₀ (R.S i) < raw R (P n) (R.S i) := by
  obtain ⟨z,d,w⟩ := pieces facts h above
  obtain ⟨t,pre,lt⟩ := discrepancy facts above.2
  have le : program pr_size R z ≤ t := le_of_not_gt fun l =>
    lt.ne ((R5TRCapSlice.readPieces facts w t).1 l)
  obtain ⟨i,rfl⟩ := R5TRPrice.decompose (R:=R) facts le
  refine ⟨z,d,i,w,pre,lt,?_⟩
  rw [← (R5TRCapSlice.readPieces facts w i).2]
  refine lt_of_le_of_lt ?_ lt
  by_cases zero : raw R Y₀ (R.S i) = R.zero
  · rw [zero, R.z]; exact R.M.zero _
  exact (aligns facts w.1 i zero).ge

theorem oldSlice (c : Chart G (axis W) (Update f) F) (t : G.edge (tokens W F) q tok)
    (loc : Located f q u x) (p : OldPair f b x y)
    (dx : M.upper x (domain W F f)) (dy : M.upper y (domain W F f))
    (ex : G.col x G.zero = mother G s r e) (ey : G.col y G.zero = mother G s a g)
    (above : Above R state r (R.S R.zero) a n Y) : R5TRPhysicalCover.Slice R state Y Y₀ (P n) :=
  slice facts (hosted facts c t loc p dx dy ex ey) above

/-- The conclusion of FirstProjectAt at a located offer, for the very same
expansion and insertion witness as the supplied steps. -/
theorem project (c : Chart G (axis W) (Update f) F) (t : G.edge (tokens W F) q tok)
    (loc : Located f q u x) (p : OldPair f b x y)
    (dx : M.upper x (domain W F f)) (dy : M.upper y (domain W F f))
    (ex : G.col x G.zero = mother G s r e) (ey : G.col y G.zero = mother G s a g)
    (above : Above R state r (R.S R.zero) a n Y)
    (steps : ∃ z, Fits R X₀ Y₀ z ∧ Steps R cap₀ a (pos₁ y) dist (program pr_size R z) Y₀ n) :
    ∃ L D A z, Logged f y s L D A ∧ Fits R X₀ Y₀ z ∧
      Steps R cap₀ a (pos₁ y) dist (program pr_size R z) Y₀ n ∧
      R5TRPhysicalCover.Slice R state Y Y₀ (P n) ∧ Support R L D a Y₀ := by
  obtain ⟨L,D,A,log,support⟩ := oldSupport facts c p dy ey
  obtain ⟨z,fit,st⟩ := steps
  exact ⟨L,D,A,z,log,fit,st,oldSlice facts c t loc p dx dy ex ey above,support⟩
end
end R5TROldSlice
