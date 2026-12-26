import R5TRPageHigher
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
namespace R5TRPage
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRHigher R5TRBooks
open R5TRAssembly
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {facts : Facts M} {a : Start f facts} {s t b x y : M.R} {i j : M.N}
open R5TRCursor
variable {n : ℕ} {st : Stage G} {u : Program.State a st} {c : Codes G}
open Request (allSlots)

def firstPool (a : Start f facts) :=
  (Page.naked a).row a (event G G.zero false) (free G (G.numeral G.zero))

/-- At each cut there is some bad row. Its name need not remain fixed. -/
theorem badAt (real : a.L = R5TRLastWord.L f a.W facts) (tr : (program a).Trace n st u)
    (bad : Bad G (firstPool a)) (hs : u.r.p.axis.has s) :
    ∃ b, (names a.W).has b ∧ Bad G (u.r.p.row a s b) := by
  obtain ⟨b,hb,v⟩ := Page.survives (Page.nakedSound a) (Page.nakedTotal a) (Page.nakedStable a)
    (naked a) (fun _ ht e => by rw [Table.first ht e]; exact ⟨_,.inr (.inl ⟨_,rfl,rfl⟩),bad⟩) (endHere G)
  obtain ⟨_,k,all⟩ := fromTrace tr
  have pre := all (absent G)
  refine Page.survives u.r.sound (Span.allTags pre) (Span.stable pre) (higherMade real k) ?_ hs
  intro t ht e
  rw [←(u.r.first _ ht).resolve_right (fun l => e ⟨_,u.r.here,l⟩)]
  rw [←u.r.joinedStart b] at v
  exact ⟨b,hb,v⟩

theorem survives (hm : 2 ≤ m) (real : a.L = R5TRLastWord.L f a.W facts)
    (tr : (program a).Trace (m-1) st u) (bad : Bad G (firstPool a)) : Bad G u.r.mothers := by
  obtain ⟨_,_,q,d⟩ := badAt real tr bad u.r.lastAt.mem
  obtain ⟨_,_,p⟩ := fromTrace tr
  have eq := Span.absentAt hm (p (absent G)) (d.1 G.zero)
  rw [eq] at d
  exact ⟨q,d⟩

theorem chosen (hm : 2 ≤ m) (real : a.L = R5TRLastWord.L f a.W facts)
    (tr : (program a).Trace (m-1) st u) (bad : Bad G (firstPool a)) :
    ∃! q, Chosen G a.P u.r.mothers q := by
  refine chooseBad G _ _ a.price.paid ?_ (fun _ h => a.price.support _ (u.r.sound.source _ h.1.1))
    (survives hm real tr bad)
  rw [Span.mothers,←Page.rowAt u.r.sound]
  exact R5TRTerminal.Initial.defined _ _ _

/-- The two entrance reconstructions suffice before any final request or exit. -/
theorem fromBodies (hm : 2 ≤ m) (real : a.L = R5TRLastWord.L f a.W facts)
    (tr : (program a).Trace (m-1) st u) {closedCmp : M.F}
    (outer : R5TRTerminal.Body G (R5TRTerminal.forests f) (R5TRTerminal.closed f closedCmp))
    (inner : ∀ q, Chosen G a.W.signs (R5TRTerminal.closed f closedCmp) q →
      R5TRTerminal.Body G (R5TRTerminal.selected G (R5TRTerminal.closed f closedCmp) q) (firstPool a)) :
    ∃ q, Chosen G a.P u.r.mothers q ∧ ∃! tok, G.edge (tokens a.W a.F) (allSlots G q) tok := by
  have bad : Bad G (firstPool a) := R5TRTerminal.startBad f a.w
    (by rw [firstPool,←Page.rowAt (Page.nakedSound a)]; exact R5TRTerminal.Initial.defined _ _ _)
    ⟨_,R5TRTerminal.closedLow f _,_,a.W.well,fun _ _ => rfl,outer,inner⟩
  obtain ⟨q,h,_⟩ := chosen hm real tr bad
  exact ⟨q,h,u.r.token h⟩

/-- The very same aliases were selected at every earlier cut. -/
theorem marked {r : Span a} {q : M.R} (h : Chosen G a.P r.mothers q) (i : M.N) :
    (∀ t, (old G).has t → G.edge (selected a.W a.H) t (G.col q i)) ∧
    (∀ t, r.p.axis.has t → G.edge r.p.marks t (G.col q i)) := by
  have z := r.marked h i
  have first := r.initMark r.lastAt.mem z
  constructor
  · intro t ht
    rcases R5TRPropagate.view G ht with rfl|⟨k,v,rfl⟩
    · exact first
    exact (selectedAt _ _ _ _).mpr ((selectedBefore a.chart (endHere G) first).2 _ ht (prior G k v))
  intro t ht
  rcases r.lastAt.max _ ht with rfl|l
  · exact z
  exact (r.sound.prev _ r.lastAt.mem _ z).1.2 _ ht l

def BodyWord (a : Start f facts) (x v : M.R) := ∃ s b d,
    x = name G s b (limit R (col f x)) d ∧ R5TRTerminal.ColumnAt f s b (col f x) ∧
    a.D.Whole R (mother G s b d) b (R5TRLastWord.trunk R (f.p.stateAt s) b) v

theorem single {v w : M.R} (h : BodyWord a x v) (g : BodyWord a x w) : v = w := by
  obtain ⟨_,_,_,d,_,l⟩ := h
  obtain ⟨_,_,_,e,_,k⟩ := g
  obtain ⟨rfl,rfl,_,rfl⟩ := nameInj (d.symm.trans e)
  exact (a.D.existsWhole ..).unique l k

theorem bodies {r : Span a} (real : a.L = R5TRLastWord.L f a.W facts)
    (h : r.mothers.has x) (g : r.mothers.has y) :
    ∃ v w, BodyWord a x v ∧ BodyWord a y w ∧ (r.mothers.lt x y ↔ a.D.Lt v w) := by
  have l := r.sound.source _ h.1.1
  have k := r.sound.source _ g.1.1
  obtain ⟨s,p,d,v,t,q,e,w,b,c,i,j,u,z,o⟩ := R5TRLastWord.bodies facts a.writes l k
    (missing l h.2) (missing k g.2)
  refine ⟨v,w,⟨s,p,d,b,i,u⟩,⟨t,q,e,c,j,z⟩,?_⟩
  change r.p.cmp a r.top x y ↔ _
  rw [Page.cmp,Start.cmp,real]
  exact o

/-- The remaining body and exit data suffice for the original End on this trace. -/
def endOf (real : a.L = R5TRLastWord.L f a.W facts) (tr : (program a).Trace (m-1) st u)
    (closedCmp : M.F)
    (outer : R5TRTerminal.Body G (R5TRTerminal.forests f) (R5TRTerminal.closed f closedCmp))
    (inner : ∀ q, Chosen G a.W.signs (R5TRTerminal.closed f closedCmp) q →
      R5TRTerminal.Body G (R5TRTerminal.selected G (R5TRTerminal.closed f closedCmp) q) (firstPool a))
    (later : ∀ q, Chosen G a.P u.r.mothers q →
      R5TRTerminal.Body G (R5TRTerminal.selected G u.r.mothers q) ((Request.pool a).row q))
    (out : ∀ q, Chosen G a.P u.r.mothers q → ∀ tok, G.edge (tokens a.W a.F) (allSlots G q) tok →
      a.Exit (allSlots G q) tok ∧ R5TRDictionary.Exit u (G.pair (allSlots G q) tok)) :
    u.r.End st.colors := by
  have data := (R5TRDictionary.canonical real tr).choose_spec
  refine ⟨closedCmp,outer,inner,naked a,⟨_,(data.2 _).1⟩,higherMade real data.1,later,?_⟩
  intro q h tok e
  have z := out q h tok e
  exact ⟨z.1,_,(data.2 _).2.2.2.mpr z.2⟩

/-- Actual construction, with no separate tail graph hypothesis. -/
theorem actual (f : Frame path R) (facts : Facts M) (w : HasW G) (sch : RealClock.Scheme G)
    (hm : 2 ≤ m) {st : Stage G} {u : Program.State (Start.actual f facts w sch) st}
    (tr : (program (Start.actual f facts w sch)).Trace (m-1) st u)
    (bad : Bad G (firstPool (Start.actual f facts w sch))) :
    ∃! q, Chosen G (Start.actual f facts w sch).P u.r.mothers q :=
  chosen hm rfl tr bad
end
end R5TRPage
