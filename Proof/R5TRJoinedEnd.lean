import R5TRJoinedPieces
import R5TRPageHigher
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace R5TRJoined
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRAssembly
open R5TRNeighbors
open R5TRSplit (Current)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {P B : Axis M} {q tok b : M.R} {n : ℕ} {S : M.F}
open R5TRTerminal (Body Children)
open Request (allSlots)
variable {s : Stage G} {u : Program.State a s} {w : M.R}

/-- On the selected real, read weakly decreasing block words. Only the
strict comparisons of the actual frozen body words need to lift. -/
def Rebuild (a : Start f facts) (q w : M.R) :=
  ∃ (C : Children G ((Request.pool a).row q)) (F : M.F),
    (∀ i, ∃ z, (words G C.letters).has z ∧ G.edge F (G.col q i) z) ∧
    ∀ i j x y, a.D.Lt (G.col w i) (G.col w j) →
      (words G C.letters).has x → (words G C.letters).has y →
      G.edge F (G.col q i) x → G.edge F (G.col q j) y → (words G C.letters).lt x y

theorem rebuild_iff (real : a.L = R5TRLastWord.L f a.W facts) {r : Span a}
    (v : Chosen G a.P r.mothers q) (sp : ∀ i, R5TRLater.Spells a (G.col q i) (G.col w i)) :
    Rebuild a q w ↔ Nonempty (Body G (R5TRTerminal.selected G r.mothers q) ((Request.pool a).row q)) := by
  have atI (i) : (R5TRTerminal.selected G r.mothers q).has (G.col q i) := ⟨v.1.1 i,i,rfl⟩
  have lt (i j) := R5TRLater.compare real (v.1.1 i) (v.1.1 j) (sp i) (sp j)
  constructor
  · rintro ⟨C,F,full,strict⟩
    refine ⟨C,F,?_,?_⟩
    · rintro _ ⟨_,i,rfl⟩
      exact full i
    rintro _ _ x y ⟨_,i,rfl⟩ ⟨_,j,rfl⟩ l
    exact strict i j x y ((lt i j).mp l)
  rintro ⟨d⟩
  exact ⟨d.children,d.blocks.graph,fun i => d.blocks.total _ (atI i),fun i j x y l =>
    d.blocks.strict _ _ x y (atI i) (atI j) ((lt i j).mpr l)⟩

abbrev Inner (a : Start f facts) := ∀ q, Chosen G a.W.signs (R5TRClosed.pool f) q →
  Nonempty (Body G (R5TRTerminal.selected G (R5TRClosed.pool f) q)
    ((Page.naked a).row a (event G G.zero false) (free G (G.numeral G.zero))))

structure Actual (a : Start f facts) : Prop where
  tail : a.L = R5TRLastWord.L f a.W facts
  price : a.P = R5TRPrice.price f a.W a.F a.w

theorem actual (f : Frame path R) (facts : Facts M) (w : HasW G) (sch : RealClock.Scheme G) :
    Actual (Start.actual f facts w sch) := ⟨R5TRLater.canonical f w sch facts,rfl⟩

theorem gradeExit (d : Actual a) (inc : ∀ x, M.upper x S → M.upper x a.U)
    (r : a.Offers n S q) (caps : R5TRPrice.Caps a.W a.F f facts q tok) : a.Exit q tok := by
  have c := a.chart
  unfold Start.Exit
  rw [d.tail,d.price] at c ⊢
  exact R5TRPrice.oneOfGrade facts a.writes c inc r caps

theorem finalExit (d : Actual a) {r : Span a} (v : Chosen G a.P r.mothers q)
    (caps : R5TRPrice.Caps a.W a.F f facts (allSlots G q) tok) : a.Exit (allSlots G q) tok := by
  have c := a.chart
  unfold Start.Exit
  rw [d.tail,d.price] at c ⊢
  exact R5TRPrice.oneOfFinal facts a.writes c (r.family v) caps

structure Last (u : Program.State a s) (q : M.R) : Prop where
  later : ∀ w, (∀ i, R5TRLater.Spells a (G.col q i) (G.col w i)) →
    (∀ i, a.D.Lt (G.col w (G.succ i)) (G.col w i)) → Rebuild a q w
  test : ∀ tok, G.edge (tokens a.W a.F) (allSlots G q) tok →
    R5TRPrice.Caps a.W a.F f facts (allSlots G q) tok ∧
    R5TRDictionary.Exit u (G.pair (allSlots G q) tok)

theorem finish (d : Actual a) (inner : Inner a) (tr : (R5TRCursor.program a).Trace (m-1) s u)
    (endAt : ∀ q, Chosen G a.P u.r.mothers q → Last u q) : Nonempty (u.r.End s.colors) := by
  obtain ⟨c,made,all⟩ := R5TRDictionary.canonical d.tail tr
  refine ⟨R5TRClosed.closedCmp f,R5TRClosed.outer f facts,fun q v => (inner q v).some,
    R5TRPage.naked a,⟨c,(all _).1⟩,R5TRPage.higherMade d.tail made,?_,?_⟩
  · intro q v
    apply Classical.choice
    obtain ⟨w,sp,lt⟩ := R5TRLater.bodyStream d.tail v
    exact ((rebuild_iff d.tail v sp).mp ((endAt q v).later w sp lt))
  intro q v tok t
  obtain ⟨caps,out⟩ := (endAt q v).test tok t
  exact ⟨finalExit d v caps,c,(all _).2.2.2.mpr out⟩
end
end R5TRJoined
