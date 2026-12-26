import R5TRJoinedPhysical
import R5TRCapStepOne
import R5TRSiblingTail
import R5TRPage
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
open R5TRCursor (program)
open Request (allSlots)
open R5TRAdvance (NoSkip Caps)
variable {s : Stage G} {u : Program.State a s}

/-- The two parts of the closed bound concern the very same physical root. -/
structure SelectedBlocks (a : Start f facts) (q tok : M.R) : Prop where
  selected : ∀ u x y, Located f q u x → ClosedPair f x y →
    ∃ i, root G y = root G (G.col (chosen a).choose i)
  strict : ∀ u x y, Located f q u x → ClosedPair f x y →
    (R5TRClosed.pool f).lt (root G x) (root G y)
  old : OldStrict a q
  read : Reads a (closed f) q tok

theorem SelectedBlocks.blocks (h : SelectedBlocks a q tok) : BlocksAt a q tok :=
  ⟨fun u x y loc pair => (below_iff a pair).mpr ⟨h.selected u x y loc pair,h.strict u x y loc pair⟩,
   h.old,h.read⟩

/-- The mixed alternative is used only for readback. All propagation is on the original pool. -/
def Bodies (r : Span a) (q : M.R) :=
  (∀ w, (∀ i, R5TRLater.Spells a (G.col q i) (G.col w i)) →
    (∀ i, a.D.Lt (G.col w (G.succ i)) (G.col w i)) → Rebuild a q w) ∨
  R5TRSibling.Bounded f q ∧ Nonempty (R5TRTerminal.Body G (R5TRTerminal.selected G r.mothers q)
    ((R5TRSibling.pool a).row q))

theorem readback (d : Actual a) {r : Span a} (v : Chosen G a.P r.mothers q) (h : Bodies r q) :
    (Request.pool a).bad q := by
  rcases h with body|⟨bounded,⟨mixed⟩⟩
  · obtain ⟨w,sp,lt⟩ := R5TRLater.bodyStream d.tail v
    obtain ⟨b⟩ := (rebuild_iff d.tail v sp).mp (body w sp lt)
    have defn : r.mothers.Defined := by
      rw [Span.mothers,←Page.rowAt r.sound]
      exact R5TRTerminal.Initial.defined _ _ _
    exact R5TRTerminal.readback a.w defn ((Request.pool a).input.defined a.H q) v.1 b
  exact R5TRSibling.readback d.tail v bounded mixed

structure Selected (a : Start f facts) : Prop where
  ordinary : ∀ i, i < m-1 → ∀ s (u : Program.State a s), (program a).Trace i s u →
    ∀ q, a.Offers i (a.mothersOf s) q → ∀ tok, G.edge (tokens a.W a.F) q tok →
      SelectedBlocks a q tok ∧ (0 < i → NoSkip u i q tok ∧ Caps u i q tok)
  inner : InnerAt a
  terminal : ∀ s (u : Program.State a s), (program a).Trace (m-1) s u →
    ∀ q, Chosen G a.P u.r.mothers q → Bodies u.r q ∧
      ∀ tok, G.edge (tokens a.W a.F) (allSlots G q) tok →
        NoSkip u (m-1) (allSlots G q) tok ∧ Caps u (m-1) (allSlots G q) tok

theorem firstExit (d : Actual a) (inc : ∀ x, M.upper x S → M.upper x a.U)
    (r : a.Offers n S q) (tok : M.R) : a.Exit q tok := by
  have c := a.chart
  unfold Start.Exit
  rw [d.tail,d.price] at c ⊢
  exact R5TRCapStep.oneOfGrade facts a.writes c inc r

theorem lastExit (d : Actual a) {r : Span a} (v : Chosen G a.P r.mothers q) (tok : M.R) :
    a.Exit (allSlots G q) tok := by
  have c := a.chart
  unfold Start.Exit
  rw [d.tail,d.price] at c ⊢
  exact R5TRCapStep.oneOfFinal facts a.writes c (r.family v)

theorem Selected.checks (h : Selected a) (hm : 2 ≤ m) (d : Actual a) : (program a).Checks := by
  constructor
  · intro q r tok t
    have b := (h.ordinary 0 (by omega) _ _ .origin q r tok t).1.blocks
    have inc : ∀ x, M.upper x a.U → M.upper x a.U := fun _ l => l
    exact ⟨pieces (pool a.W facts) inc r t (bounds d (a.family inc r) t b) b.read,firstExit d inc r tok⟩
  intro j hj s u tr q r tok t
  obtain ⟨b,step⟩ := h.ordinary _ hj s u tr q r tok t
  have inc := u.r.sub u.projects
  obtain ⟨skip,caps⟩ := step (Nat.succ_pos _)
  exact ⟨pieces (pool a.W facts) inc r t (bounds d (a.family inc r) t b.blocks) b.read,firstExit d inc r tok,
    R5TRAdvance.tests tr d.tail d.price t (R5TRAdvance.offered r) skip caps⟩

theorem startBad (h : InnerAt a) : Bad G (R5TRPage.firstPool a) := by
  apply R5TRTerminal.startBad f a.w
  · unfold R5TRPage.firstPool
    rw [←Page.rowAt (Page.nakedSound a)]
    exact R5TRTerminal.Initial.defined _ _ _
  exact ⟨_,R5TRTerminal.closedLow f _,_,a.W.well,fun _ _ => rfl,R5TRClosed.outer f facts,
    fun q v => (inner h q v).some⟩

/-- The original terminal laws use only badness of the original request pool.
The mixed branch does not assert `Span.End.later` for that pool. -/
theorem Selected.lastLaws (h : Selected a) (hm : 2 ≤ m) (d : Actual a)
    (tr : (program a).Trace (m-1) s u) : LastLaws (readings path) m u.r.rows := by
  have last := h.terminal s u tr
  have bad (q) (v : Chosen G a.P u.r.mothers q) := readback d v (last q v).1
  refine ⟨a.price.paid,fun _ v => a.price.support _ (u.r.sound.source _ v.1.1),?_,
    R5TRPage.survives hm d.tail tr (startBad h.inner),bad,?_,?_,?_⟩
  · change u.r.mothers.Defined
    rw [Span.mothers,←Page.rowAt u.r.sound]
    exact R5TRTerminal.Initial.defined _ _ _
  · intro q v
    obtain ⟨tok,t,_⟩ := u.r.token v
    exact ⟨_,(Request.keptAt _ _ _).mpr ⟨tok,rfl,t⟩⟩
  · intro q b v t
    obtain ⟨tok,rfl,sign⟩ := (Request.keptAt _ _ _).mp t
    obtain ⟨skip,caps⟩ := (last q v).2 tok sign
    obtain ⟨c,test⟩ := R5TRAdvance.tests tr d.tail d.price sign (R5TRAdvance.final v) skip caps
    exact u.r.route v sign (lastExit d v tok) test (bad q v)
  intro q b x _ t v
  obtain ⟨tok,rfl,_⟩ := (Request.keptAt _ _ _).mp t
  obtain ⟨_,_,pre⟩ := R5TRCursor.fromTrace tr
  change ((u.r.p.full a u.r.top).row _).has x at v
  rw [Page.fullAt] at v
  exact (notAbsent a.W (stamped a.W _) (Span.absentAt hm (pre (absent G)) v)).elim

def Selected.construction (h : Selected a) (hm : 2 ≤ m) (d : Actual a) : f.Construction := by
  have c := h.checks hm d
  refine ⟨(program a).plan,base G,(program a).lastRows,namesPaid a.W,pointPaid G,Program.step c,?_⟩
  intro s done _
  have v := Program.reached c done le_rfl
  rw [Program.lastRows,dif_pos v]
  exact h.lastLaws hm d v.choose_spec

def SelectedInputs := ∀ m, 2 ≤ m → ∀ (M : Model) (G : Ground M),
  ∀ (sch : RealClock.Scheme G) (w : HasW G) (facts : Facts M) (path : R5TRClock.Path m G),
  ∀ [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R),
  Selected (Start.actual f facts w sch)

theorem seed (h : SelectedInputs) : PerSeed := by
  apply R5TRAlignment.perSeed
  intro n hn N K sch w facts path inst z R f
  exact ⟨(h n hn N K sch w facts path f).construction hn (actual f facts w sch)⟩

theorem upperActual (h : SelectedInputs) : R5AdmissibleDomain.B (seed h).globalWO <
    OmegaY.PTO.Gap.Thin.Bare.pto R5UpperEnumeration.UNamed := R5TranslateCombined.Eval.upper_checked (seed h)
end
end R5TRJoined
