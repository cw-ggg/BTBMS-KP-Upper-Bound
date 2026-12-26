import R5TRHigherPay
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

/-- No positive-clock data are requested at the first entrance. -/
structure Base (W : Window G) (F : M.F) (f : Frame path R) (facts : Facts M)
    (S cmp live rel : M.F) : Prop extends Parts W F f facts 0 S cmp where
  books : ∀ q, Presentation ((frozen W f facts).rows f 0 S) q → ∀ tok,
    G.edge (tokens W F) q tok → ∃ B,
      R5TRFibres.Cuts W F f facts B q tok cmp live rel ∧
      (∀ p, M.upper p S ↔ ∃ j, G.edge B.selected (last G) (G.pair p (G.numeral j)))

variable {live : M.F}

def Base.physical (h : Base W F f facts S cmp live rel) (w : HasW G)
    (chart : Chart G (axis W) (Update f) F) : f.Physical 0 ((frozen W f facts).rows f 0 S) := by
  apply R5TRReadback.physical w h.toParts.layout (finish W F f live rel)
  · intro q tok r u
    obtain ⟨B,b,_⟩ := h.books q ⟨r.1.1,r.2⟩ tok u
    exact ⟨Table.route facts w b.book (b.start w chart u) (b.stop chart)
      (R5TRReadback.readback w h.toParts.layout q r)⟩
  · intro q tok t _ _ v
    exact actualLocate facts chart ⟨tok,rfl⟩ ((finishAt W F f live rel _ _).mp v).2
  intro α t v
  exact actualEntrance ((finishAt W F f live rel _ _).mp v).2

def Prepared (W : Window G) (F : M.F) (f : Frame path R) (facts : Facts M)
    (i : ℕ) (S : M.F) (A E : Axis M) : Prop := match i with
  | 0 => ∃ cmp live rel, Base W F f facts S cmp live rel
  | j+1 => ∃ cmp rel, Data W F f facts (j+1) S cmp rel A E

theorem Prepared.physical (h : Prepared W F f facts n S A E) (w : HasW G)
    (chart : Chart G (axis W) (Update f) F) : Nonempty (f.Physical n ((frozen W f facts).rows f n S)) := by
  cases n with
  | zero =>
    obtain ⟨_,_,_,b⟩ := h
    exact ⟨b.physical w chart⟩
  | succ i =>
    obtain ⟨_,_,b⟩ := h
    exact ⟨b.physical w chart⟩

theorem Prepared.paid (h : Prepared W F f facts n S A E) (w : HasW G)
    (chart : Chart G (axis W) (Update f) F) : Paid ((frozen W f facts).rows f n S).colors := by
  obtain ⟨p⟩ := h.physical w chart
  exact pay w ((frozen W f facts).finite f n S facts) ((f.layer facts p).receipt (falls path facts))
end
end R5TRHigher
