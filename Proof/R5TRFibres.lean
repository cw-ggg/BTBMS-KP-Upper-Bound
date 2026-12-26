import R5TRFibresLast
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRFibres
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback
noncomputable section
open R5TRPropagate R5WCode
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {G : Ground M} (W : Window G) (F : M.F)
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} (f : Frame path R) (facts : Facts M)

/-- A local book for each distinct-mother presentation. Both comparisons
are measured on the unchanged static aliases at their own physical cursor. -/
def Books (cmp live rel : M.F) := ∀ q, Presentation (T f (frozen W f facts) (axisPaid W) F 0) q →
    ∀ tok, G.edge (tokens W F) q tok → ∃ B, Cuts W F f facts B q tok cmp live rel

variable {W F f facts} {D : Frozen G} {cmp live rel : M.F}

/-- An arbitrary grade with the *actual* first table and full last pool.
Only the transport between those two endpoints remains grade-dependent. -/
def physicalAt (facts : Facts M) (w : HasW G) (c : Chart G (axis W) (Update f) F)
    {n : ℕ} (s : Split W F f D n cmp) (rel : M.F)
    (routes : ∀ q tok, (T f D (axisPaid W) F n).Request q → G.edge (tokens W F) q tok →
      Nonempty (R5TRClock.Route G ((bottom W F f cmp).row q)
        ((fullTarget f (axisPaid W) F (grade G n) rel).row (G.pair q tok)))) :
    f.Physical n (T f D (axisPaid W) F n) :=
  R5TRReadback.physical w (layout facts s) (fullTarget f (axisPaid W) F (grade G n) rel)
    routes (fun _ tok _ _ _ => actualLocate facts c ⟨tok,rfl⟩) (fun _ _ => actualEntrance)

/-- At grade one the route itself is obtained from the old cut book. -/
def physical (w : HasW G) (c : Chart G (axis W) (Update f) F)
    (s : Split W F f (frozen W f facts) 0 cmp) (v : Books W F f facts cmp live rel) :
    f.Physical 0 (T f (frozen W f facts) (axisPaid W) F 0) := by
  apply R5TRReadback.physical w (layout facts s) (finish W F f live rel)
  · intro q tok r u
    obtain ⟨B,b⟩ := v q ⟨r.1.1,r.2⟩ tok u
    exact ⟨Table.route facts w b.book (b.start w c u) (b.stop c) ((supply facts w s).2.2 q r)⟩
  · intro q tok t _ _ h
    exact actualLocate facts c ⟨tok,rfl⟩ ((finishAt W F f live rel _ _).mp h).2
  intro α t h
  exact actualEntrance ((finishAt W F f live rel _ _).mp h).2

theorem paid (w : HasW G) (c : Chart G (axis W) (Update f) F)
    (s : Split W F f (frozen W f facts) 0 cmp) (v : Books W F f facts cmp live rel) :
    Paid (T f (frozen W f facts) (axisPaid W) F 0).colors :=
  pay w (supply facts w s).1 ((f.layer facts (physical w c s v)).receipt (falls path facts))

/-- The chart, the lookup, the tokens, and the issuance graph are all
constructed on this path before either remaining local hypothesis is used. -/
theorem build (f : Frame path R) (facts : Facts M) (w : HasW G) (sch : RealClock.Scheme G) :
    ∃ (W : Window G) (F : M.F), Chart G (axis W) (Update f) F ∧
      let A := T f (frozen W f facts) (axisPaid W) F 0
      A.FiniteRows ∧ f.Certified 0 A ∧
      (∀ q, (∀ i, A.Offer (G.col q i)) → ∃! tok, G.edge (tokens W F) q tok) ∧
      ∀ cmp live rel, Split W F f (frozen W f facts) 0 cmp → Books W F f facts cmp live rel →
        Nonempty (f.Physical 0 A) ∧ Paid A.colors := by
  obtain ⟨W⟩ := window G w
  obtain ⟨F,c⟩ := R5TRRegistration.build f sch (axisPaid W)
  exact ⟨W,F,c,(frozen W f facts).finite f 0 _ facts,(frozen W f facts).sources f 0 _,
    fun _ => grant W F,fun _ _ _ s v => ⟨⟨physical w c s v⟩,paid w c s v⟩⟩

end
end R5TRFibres
