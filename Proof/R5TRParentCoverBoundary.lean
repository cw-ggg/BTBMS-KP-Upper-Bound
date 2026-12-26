import R5TRAdvanceBoundary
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
open R5TRTrack R5TRAdvance
open R5TRNest (Logged)
open scoped R5WCode

/-- 与 R5TRAdvance.Boundary 同一印记检查，允许有父首坏行。 -/
def ParentBoundary (u : Program.State a s) (n : ℕ) (q tok : M.R) :=
  ∀ t r x b, Drop u n q tok t r x b → b ≠ absent G →
  ∀ z, Used f x (u.r.p.cursor.atCut t x) q z → G.edge u.r.p.marks r z →
  ∀ l L D A j, Logged f x l L D A → j < L → G.col A j = b →
  let X := R.M.atIndex D L
  let N := u.r.p.cursor.atCut r x
  ∀ y e, Along a u.r.p r b x z y e → Aim f l (R.pair X N) (R.M.atIndex D j) y →
  ∀ Y d, G.col y G.zero = mother G l Y d →
  ∀ c, R5TRCursor.Made a n s u c → c.right (c.boundary r) = r →
  ∀ k, limit R (col f y) ≤ k → k < program pr_count R (col f y) →
    (R.S k = u.r.p.cursor.atCut r y ∨ k = u.r.p.cursor.atCut r y) →
    (Native.Fits R (col f x) N (col f y) (R.S k) Y X ↔
      (u.r.run c (G.pair q tok)).Stamp (a.B (G.pair q tok)) r y k)
end
end R5TRParentCover
