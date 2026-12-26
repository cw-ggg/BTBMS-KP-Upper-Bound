import R5TRHigherJoin
import R5TRHigherLate
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRHigher
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres
noncomputable section
variable {M : Model} {G : Ground M}

variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {f : Frame path R} {B : Table G} {C : Run G} {n : ℕ}
  {D : Frozen G} {A E : Axis M} {s t x y b : M.R}
variable {W : Window G} {F S cmp rel : M.F} {facts : Facts M} {q tok : M.R}

/-- Read only the selected mothers at the relevant entrance. -/
theorem liftOffer (sub : ∀ p, M.upper p S → Written G (axis W) F p)
    (v : (D.rows f n S).Offer x) : (T f D (axisPaid W) F n).Offer x := by
  obtain ⟨p,j,k,a,e⟩ := v
  exact ⟨p,j,k,⟨(written_iff G (axisPaid W) _ _).mpr (sub _ a.1),a.2⟩,e⟩

/-- The block decomposition only needs to work on selected presentations,
although its witness may use the original larger `T` to index the compare graph. -/
structure Parts (W : Window G) (F : M.F) (f : Frame path R) (facts : Facts M)
    (n : ℕ) (S cmp : M.F) : Prop where
  sub : ∀ p, M.upper p S → Written G (axis W) F p
  split : ∀ q, Presentation ((frozen W f facts).rows f n S) q → ∀ tok,
    G.edge (tokens W F) q tok → Nonempty (Blocks W F f (frozen W f facts) n cmp q tok)
def Parts.layout (h : Parts W F f facts n S cmp) :
    Layout f n ((frozen W f facts).rows f n S) (bottom W F f cmp) where
  sources := (frozen W f facts).sources f _ _
  issued := issued W F f
  tokens := tokens W F
  localData := by
    intro q r
    obtain ⟨tok,u,_⟩ := grant W F (fun i => liftOffer h.sub (r.1 i))
    obtain ⟨a⟩ := h.split q r tok u
    refine ⟨tok,u,⟨a.letters,⟨a.lists.graph,a.lists.total,a.lists.valid,a.lists.first⟩,
      fun b z => (a.cases b z).imp_right fun g => ⟨g.1,?_⟩⟩⟩
    intro t v
    obtain ⟨p,k⟩ := g.2 t v
    have o := releaseOrigin W F f facts k
    exact ⟨o,(bottomAt W F f cmp u _).mpr o⟩

structure Data (W : Window G) (F : M.F) (f : Frame path R) (facts : Facts M)
    (n : ℕ) (S cmp rel : M.F) (oldColours timing : Axis M) : Prop
    extends Parts W F f facts n S cmp where
  books : ∀ q, Presentation ((frozen W f facts).rows f n S) q → ∀ tok,
    G.edge (tokens W F) q tok → ∃ B, ∃ C : Run G,
      C.axis = timing ∧ Fields W F f facts B (G.pair q tok) ∧
      Roster W f B C S ∧ (Eligible B C q → Run.Book f B C (frozen W f facts) (sum G (point G) oldColours) n) ∧
      (∀ x y, B.lt x (B.pos R (some G.zero) x) y (B.pos R (some G.zero) y) ↔
         G.edge cmp q (G.pair x y)) ∧
      ∀ x y, B.lt x (C.cut C.top x) y (C.cut C.top y) ↔ G.edge rel (G.pair q tok) (G.pair x y)

namespace Data
variable (h : Data W F f facts n S cmp rel A E)

include h

theorem routes (w : HasW G) (chart : Chart G (axis W) (Update f) F)
    (r : ((frozen W f facts).rows f n S).Request q) (u : G.edge (tokens W F) q tok) :
    Nonempty (R5TRClock.Route G ((bottom W F f cmp).row q)
      ((fullTarget f (axisPaid W) F (grade G n) rel).row (G.pair q tok))) := by
  obtain ⟨B,C,_,a,hist,next,sc,ec⟩ := h.books q ⟨r.1.1,r.2⟩ tok u
  have k := next (eligible chart a hist (D:=frozen W f facts) (n:=n) ⟨r.1.1,r.2⟩ u)
  have start : B.fibres.row (event G G.zero false) = (bottom W F f cmp).row q := by
    apply axisEq (a.firstMem w chart u cmp)
    intro x y
    have g := a.book.finite G.zero false
    rw [g.retained,g.cmp]; exact sc _ _
  have bad := R5TRReadback.readback w h.toParts.layout q r
  let b := Table.route facts w a.book start rfl bad
  have endEq := Run.endEq a chart k (fun i => liftOffer h.sub (r.1.1 i)) ec
  let d := Run.route k facts rfl endEq (b.carry bad)
  have greatest (i) (hi : (old G).has i) : i = last G ∨ (old G).lt i (last G) := by
    rcases R5TRPropagate.view G hi with e|⟨j,l,rfl⟩
    · exact .inl e
    exact .inr (prior G j l)
  exact Join.chain (endHere G) greatest k.beginAt k.first b.first bad (Run.initEq k).symm
    d.last b.clocks.2 b.clocks.1 d.clocks.1 b.support d.support b.pairs d.pairs

omit h in
def physical (h : Data W F f facts n S cmp rel A E) (w : HasW G)
    (chart : Chart G (axis W) (Update f) F) :
    f.Physical n ((frozen W f facts).rows f n S) :=
  R5TRReadback.physical w h.toParts.layout (fullTarget f (axisPaid W) F (grade G n) rel)
    (fun _ _ => h.routes w chart) (fun _ tok _ _ _ => actualLocate facts chart ⟨tok,rfl⟩)
    (fun _ _ => actualEntrance)

theorem paid (w : HasW G) (chart : Chart G (axis W) (Update f) F) :
    Paid ((frozen W f facts).rows f n S).colors :=
  pay w ((frozen W f facts).finite f n S facts)
    ((f.layer facts (h.physical w chart)).receipt (falls path facts))
end Data
end
end R5TRHigher
