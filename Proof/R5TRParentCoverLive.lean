import R5TRParentCoverSelect
import R5TRParentCoverBoundary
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
local notation "atR" => u.r.p.cursor.atCut r
local notation "K" => Table.key (G:=G)

open R5TRAdvanceCover
open R5TRAdvance
local notation "hx" => Drop u n q tok t r x b

theorem check (bd : ParentBoundary u n q tok) (h : hx) (ne : b ≠ absent G)
    (use : Used f x j₀ q z) (sel : G.edge (pg).marks r z) : Check u n q tok r x b z := by
  intro l L D A j m' lt lab X query y d good
  have mark := good.1.2.2.1
  obtain ⟨c,made,right,_⟩ := h.event
  have test (Y g) (eq : G.col y G.zero = mother G l Y g) :
      Adjacent u n q tok r x y X Y :=
    ⟨c,made,right,bd _ _ _ _ h ne _ use sel _ _ _ _ _ m' lt lab _ _ good.1 good.2.1 _ _ eq c made right⟩
  refine ⟨?_,fun _ => test⟩
  intro _ Y g ey
  have raw := exactColumn (a:=a) (u.r.sound.source _ (u.r.sound.prev _ h.adj.2.1 _ mark).1.1) ey
  obtain ⟨lo,hi⟩ := bounds h mark ey (test _ _ ey)
  exact Native.localTest R facts _ _ _ _ _ _ _ m'.2.2 raw lo hi

/-- 真实有父降标，在任意给定最小坏列选到原生路径，并在这个坐标保原严格差。 -/
theorem liveOfBoundary (bd : ParentBoundary u n q tok)
    (tr : (R5TRCursor.program a).Trace n s u)
    (real : a.L = R5TRLastWord.L f a.W facts) (paid : a.P = price f a.W a.F a.w)
    (h : hx) (ne : b ≠ absent G) (use : Used f x j₀ q z) (sel : G.edge (pg).marks r z)
    (pick : Chosen G a.P ((pg).row a r b) v) :
    ∃ i, let y := G.col v i
         Sender u q t r b x z y ∧ Hit u n q tok r b x z y ∧
         ((pg).row a r b).lt x y ∧ a.P.lt x y := by
  obtain ⟨i,p,hit⟩ := select tr real paid h ne use sel pick (check bd h ne use sel)
  have dy := u.r.sound.source _ (pick.1.1 i).1.1
  have dx := u.r.sound.source _ h.hit.1.1
  obtain ⟨U,ux⟩ := R5TRLastWord.readExists a.D dx ((atR) x)
  obtain ⟨V,vy⟩ := R5TRLastWord.readExists a.D dy ((atR) (G.col v i))
  refine ⟨i,p,hit,?_,p.cheaper⟩
  change G.edge (R5TRBooks.compare a.W f a.L) (K x ((atR) x)) (K (G.col v i) ((atR) (G.col v i)))
  rw [real]
  exact (R5TRLastWord.agreement facts a.writes dx dy (memHead _ _ _ a.writes dx h.hit.2)
    (memHead _ _ _ a.writes dy p.reach.2.2.2)).mpr
    ((R5TRLastWord.onReads facts ux vy).mpr (strict h p hit ux vy))
end
end R5TRParentCover
