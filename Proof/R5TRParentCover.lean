import R5TRParentCoverJoin
import R5TRBoundary
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
namespace R5TRParentCover
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame R5TRReadback
open R5TRAssembly R5TRHigher R5TRHigher.Join R5TRBooks R5TRRegistration R5TRPropagate
open R5TRFibres R5TRPrice
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {s : Stage G} {u : Program.State a s}
  {n : ℕ} {r t b x y v q tok : M.R}
open scoped R5WCode
open R5TRTrack
variable {z : M.R}
local notation "pg" => u.r.p
local notation "j₀" => u.r.p.cursor.atCut t x
variable {l d₁ d₂ : M.N} {e g : M.R}
open R5TRAdvanceCover
open R5TRAdvance
local notation "src" => G.col x G.zero = mother G l d₁ e
local notation "dst" => G.col y G.zero = mother G l d₂ g
local notation "hx" => Drop u n q tok t r x b

theorem parentBoundary : ParentBoundary u n q tok := by
  intro t r x b h ne z _ _ l L D A j lg _ _ X N y d along _ Y g ey c made _ k lo hi _
  exact R5TRBoundary.slot made h ne (u.r.sound.prev _ h.adj.2.1 _ along.2.2.1).1 along.2.1 lg.2.1 ey lo hi

/-- 对任意原给的 Sender 也能推出末项检查，包含首坏行。 -/
theorem adjacent (h : hx) (ne : b ≠ absent G) (anc : Ancestor f x y)
    (sel : G.edge (pg).marks r y) (ex : src) (ey : dst) :
    Adjacent u n q tok r x y d₁ d₂ := by
  obtain ⟨c,made,right,_⟩ := h.event
  exact ⟨c,made,right,fun _ lo hi _ => R5TRBoundary.slot made h ne
    (u.r.sound.prev _ h.adj.2.1 _ sel).1 anc ex ey lo hi⟩

/-- 原给的 Sender 本身通过相邻前缀检查。 -/
theorem atSender (h : hx) (p : Sender u q t r b x z y) (ex : src) (ey : dst) :
    Adjacent u n q tok r x y d₁ d₂ :=
  adjacent h (R5TRAbsentBody.sender_ne h p) p.reach.2.1 p.reach.2.2.1 ex ey

theorem live (tr : (R5TRCursor.program a).Trace n s u)
    (real : a.L = R5TRLastWord.L f a.W facts) (paid : a.P = price f a.W a.F a.w)
    (h : hx) (ne : b ≠ absent G) (use : Used f x j₀ q z) (sel : G.edge (pg).marks r z)
    (pick : Chosen G a.P ((pg).row a r b) v) :
    ∃ i, let y := G.col v i
         Sender u q t r b x z y ∧ Hit u n q tok r b x z y ∧
         ((pg).row a r b).lt x y ∧ a.P.lt x y :=
  liveOfBoundary parentBoundary tr real paid h ne use sel pick

theorem reselect (tr : (R5TRCursor.program a).Trace n s u)
    (real : a.L = R5TRLastWord.L f a.W facts) (paid : a.P = price f a.W a.F a.w)
    (h : hx) (p : Sender u q t r b x z y) (pick : Chosen G a.P ((pg).row a r b) v) :
    ∃ i, let w := G.col v i
         Sender u q t r b x z w ∧ Hit u n q tok r b x z w ∧
         ((pg).row a r b).lt x w ∧ a.P.lt x w :=
  reselectOfBoundary parentBoundary tr real paid h p pick

theorem exitAt (tr : (R5TRCursor.program a).Trace n s u)
    (real : a.L = R5TRLastWord.L f a.W facts) (paid : a.P = price f a.W a.F a.w)
    (token : G.edge (tokens a.W a.F) q tok)
    (moms : ∀ t r x b, Drop u n q tok t r x b → Support f u.r.p r x (u.r.p.cursor.atCut t x) q) :
    R5TRDictionary.Exit u (G.pair q tok) :=
  exitAtOfBoundary parentBoundary tr real paid token moms

theorem exit (tr : (R5TRCursor.program a).Trace n s u)
    (real : a.L = R5TRLastWord.L f a.W facts) (paid : a.P = price f a.W a.F a.w)
    (token : G.edge (tokens a.W a.F) q tok)
    (moms : ∀ i, M.upper (Register.mom G q i) (a.mothersOf s)) :
    R5TRDictionary.Exit u (G.pair q tok) :=
  exitOfBoundary parentBoundary tr real paid token moms

theorem tests (tr : (R5TRCursor.program a).Trace n s u)
    (real : a.L = R5TRLastWord.L f a.W facts) (paid : a.P = price f a.W a.F a.w)
    (token : G.edge (tokens a.W a.F) q tok)
    (moms : ∀ i, M.upper (Register.mom G q i) (a.mothersOf s)) :
    ∃ c, u.r.Tests c (G.pair q tok) s.colors n :=
  testsOfBoundary parentBoundary tr real paid token moms

variable {w : HasW G} {sch : RealClock.Scheme G}
local notation "A" => Start.actual f facts w sch

theorem offerTests {u : Program.State A s} (tr : (R5TRCursor.program A).Trace n s u)
    (h : (A).Offers n ((A).mothersOf s) q) (token : G.edge (tokens (A).W (A).F) q tok) :
    ∃ c, u.r.Tests c (G.pair q tok) s.colors n :=
  tests tr rfl rfl token (offered h)

local notation "allQ" => Request.allSlots G q

theorem finalTests {u : Program.State A s} (tr : (R5TRCursor.program A).Trace n s u)
    (h : Chosen G (A).P u.r.mothers q) (token : G.edge (tokens (A).W (A).F) allQ tok) :
    ∃ c, u.r.Tests c (G.pair allQ tok) s.colors n :=
  tests tr rfl rfl token (final h)
end
end R5TRParentCover
