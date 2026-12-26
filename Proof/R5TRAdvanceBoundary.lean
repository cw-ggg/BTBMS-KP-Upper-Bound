import R5TRAdvanceAligned
import R5TRAdvanceProbe
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
namespace R5TRAdvance
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame R5TRReadback
open R5TRAssembly R5TRHigher R5TRHigher.Join R5TRBooks R5TRRegistration R5TRPropagate
open R5TRFibres R5TRPrice
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {s : Stage G} {u : Program.State a s} {J : Program a}
  {n : ℕ} {p d : Page G} {r t b x y v q tok : M.R}
open scoped R5WCode
open R5TRTrack
open R5TRNest (Logged idNum seesEarlier atPrefix)
variable {z e A : M.R} {l D L i j k c h : M.N}
local notation "adr" => R.M.atIndex D
local notation "pg" => u.r.p
local notation "j₀" => u.r.p.cursor.atCut t x
local notation "j₁" => u.r.p.cursor.atCut r x

/-- Two tests for an ancestor with the original full column numbers.
No check is made on any bare prefix, or beyond the true end. -/
def Boundary (u : Program.State a s) (n : ℕ) (q tok : M.R) :=
  ∀ t r x b, Drop u n q tok t r x b → b ≠ absent G → ¬u.r.p.First a r b →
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

theorem exactColumn (dy : M.upper y (domain a.W a.F f)) (ey : G.col y G.zero = mother G l c e) :
    program pr_column R (R.pair (f.p.stateAt l) c) = R.S (col f y) := by
  obtain ⟨_,_,_,eq,src⟩ := R5TRBooks.source f ((domainAt _ _ _ _).mp dy).1
  have mx := (congrArg (fun w => G.col w G.zero) eq).trans (aliasMother G _ _ _ _)
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (ey.symm.trans mx)
  exact src

theorem length (h : Drop u n q tok t r x b) :
    limit R (col f x) < j₁ ∧ j₁ ≤ program pr_count R (col f x) := by
  obtain ⟨c,v,_⟩ := h.event
  have lo := (v.tracks.range _ _ h.adj.1 h.old.1).1
  have dx := u.r.sound.source _ h.old.1.1
  obtain ⟨_,_,_,_,src⟩ := R5TRBooks.source f ((domainAt _ _ _ _).mp dx).1
  obtain ⟨_,_,hit,_⟩ := h.old.2.resolve_left (fun e => notAbsent a.W (stamped a.W _) e.2)
  have len := rowLength f facts src ((slot_of_column R facts src _).trans hit)
  rw [R.less] at len
  rw [h.step,R.s]
  exact ⟨R.M.lt_next_iff.mpr lo,(R.M.next _ _).mpr len⟩

theorem matching (test : Boundary u n q tok) : Matching u n q tok := by
  intro t r x b h ne init z use mark l L D A j m lt lab Q y e path aim c d ey
  obtain ⟨g,v,right,_⟩ := h.event
  have hr := h.adj.2.1
  have hy := (u.r.sound.prev _ hr _ path.2.2.1).1
  have raw := exactColumn (a:=a) (u.r.sound.source _ hy.1) ey
  have lo := (v.tracks.range _ _ hr hy).1
  have pass := (v.prefixes (G.pair q tok)).passed r y hr hy
  have pair := test t r x b h ne init z use mark l L D A j m lt lab y e path aim c d ey g v right
  have count : (pg).cursor.atCut r y ≤ program pr_count R (col f y) := by
    by_contra! bad
    obtain ⟨k,H,f'⟩ := R5TRCursor.slotBelow facts (bad.trans_le (v.tracks.range _ _ hr hy).2)
    have e' := rowLength f facts raw ((slot_of_column R facts raw _).trans f')
    rw [R.less] at e'
    exact (lt_irrefl _ e')
  apply Native.localTest R facts _ _ _ _ _ _ _ m.2.2 raw
  · rcases lo.eq_or_lt with eq|lt
    · rw [←eq]
      exact Native.initial R facts _ _ _ _ _ (length h).1 (length h).2
    obtain ⟨k,rk⟩ := (G.ar.pred ((pg).cursor.atCut r y)).resolve_left (by
      intro h; rw [h,f.p.zero,R.z] at lt; exact (R.M.zero _).not_gt lt)
    rw [f.p.succ] at rk
    have prev : k < (pg).cursor.atCut r y := by rw [←rk,R.s]; exact R.M.lt_next _
    have bound : limit R (col f y) ≤ k := by
      rw [←rk,R.s] at lt; exact R.M.lt_next_iff.mp lt
    have fit := (pair k bound (prev.trans_le count) (.inl rk)).mpr
      (((pass k).mp prev).resolve_left (not_lt.mpr bound)).2
    rwa [rk] at fit
  intro endAt yes
  exact lt_irrefl _ ((pass _).mpr (.inr ⟨lo,(pair _ lo endAt (.inr rfl)).mp yes⟩))

theorem testsOfBoundary (tr : (R5TRCursor.program a).Trace n s u)
    (real : a.L = R5TRLastWord.L f a.W facts) (paid : a.P = price f a.W a.F a.w)
    (token : G.edge (tokens a.W a.F) q tok)
    (moms : ∀ i, M.upper (Register.mom G q i) (a.mothersOf s))
    (bounds : Boundary u n q tok) (caps : Caps u n q tok) :
    ∃ c, u.r.Tests c (G.pair q tok) s.colors n :=
  testsOfMatch tr real paid token moms (matching bounds) caps
end
end R5TRAdvance
