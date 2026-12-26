import R5TRAssemblyStable
import R5TRLastWord
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
namespace R5TRAssembly
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRHigher R5TRBooks
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {W : Window G} {F H L S : M.F} {P : Axis M} {facts : Facts M} {n : ℕ} {q tok : M.R}
open Request (allSlots)
namespace Span
variable {a : Start f facts} (r : Span a) {c : Codes G} {α : M.R}

def mothers := r.p.row a r.top (absent G)

def rows : LastRows G := ⟨r.mothers,a.P,Request.pool a,r.p.full a r.top,Request.kept a⟩

theorem marked (v : Chosen G a.P r.mothers q) (i : M.N) : G.edge r.p.marks r.top (G.col q i) := by
  refine r.sound.picks _ r.lastAt.mem _ (.inl rfl) q v (.inl ?_) i
  intro b hb l
  rcases l with ⟨_,u|u⟩|⟨_,u,_⟩
  · exact (notAbsent a.W u rfl).elim
  · exact (u.1 rfl).elim
  exact (notAbsent a.W u rfl).elim

theorem picked (v : Chosen G a.P r.mothers q) (i : M.N) :
    ∃ j, G.edge r.p.marks r.top (G.pair (Register.mom G (allSlots G q) i) (G.numeral j)) := by
  have g := r.marked v (G.ar.raw.left i)
  have x := r.sound.source _ (r.sound.prev _ r.lastAt.mem _ g).1.1
  obtain ⟨_,_,_,_,e,_⟩ := ((domainAt a.W a.F f _).mp x).1
  rw [Register.mom,Request.motherAt,e,aliasMother]
  rw [e] at g
  exact ⟨_,g⟩

theorem family (v : Chosen G a.P r.mothers q) : a.FamilyAt (allSlots G q) := by
  intro i
  obtain ⟨j,h⟩ := r.picked v i
  exact (mothersAt a.W a.H _).mpr ⟨j,r.initMark r.lastAt.mem h⟩

theorem token (v : Chosen G a.P r.mothers q) :
    ∃! tok, G.edge (tokens a.W a.F) (allSlots G q) tok :=
  Request.grant _ _ _ fun i => a.written _ (r.family v i)

local notation "Q" => allSlots G q
local notation "σ" => G.pair Q tok

theorem eligible (v : Chosen G a.P r.mothers q) (u : G.edge (tokens a.W a.F) Q tok) :
    Eligible (a.B σ) (r.run c σ) Q := by
  intro i
  obtain ⟨j,h⟩ := r.picked v i
  obtain ⟨β,⟨hb,w⟩,lt⟩ := ((tokenAt _ _ _ _).mp u).1 i
  let x := G.pair (Register.mom G Q i) (G.numeral j)
  have g : G.edge a.F β (G.col x G.zero) := by rw [show G.col x G.zero = _ from (R5TRBooks.sides G _ _).1]; exact w
  have z := r.initMark r.lastAt.mem h
  refine ⟨j,?_,?_⟩
  · intro s hs
    have k : G.edge (selected a.W a.H) s x := by
      rcases R5TRPropagate.view G hs with rfl|⟨i,b,rfl⟩
      · exact z
      exact (selectedAt _ _ _ _).mpr ((selectedBefore a.chart (endHere G) z).2 _ hs (prior G i b))
    obtain ⟨b,y⟩ := chosenTag a.chart hs ((selectedAt _ _ _ _).mp k)
    exact ⟨k,b,(onSheet a.W a.F f a.w a.cmp a.H a.P σ s x b).mpr
      ⟨selectedBefore a.chart hs k,y⟩,earlierName a.writes hb g lt y⟩
  intro s hs
  have k : G.edge r.p.marks s x := by
    rcases r.lastAt.max _ hs with rfl|l
    · exact h
    exact (r.sound.prev _ r.lastAt.mem _ h).1.2 _ hs l
  obtain ⟨d,b,y⟩ := r.sound.prev _ hs _ k
  exact ⟨k,b,(r.label c σ _ _ _).mpr ⟨d,y⟩,earlierName a.writes hb g lt y⟩

theorem route {A : Axis M} (v : Chosen G a.P r.mothers q) (u : G.edge (tokens a.W a.F) Q tok)
    (one : a.Exit Q tok) (test : r.Tests c σ A (m-1)) (bad : (Request.pool a).bad q) :
    Nonempty (R5TRClock.Route G ((Request.pool a).row q) ((r.p.full a r.top).row (stamp G σ))) := by
  have d := a.fields (r.family v) u one
  have k := r.book c σ u rfl d.book test (r.eligible v u)
  have start : (a.B σ).fibres.row (event G G.zero false) = (Request.pool a).row q :=
    (R5TRBooks.start facts a.w a.writes u a.H a.cmp).trans (Request.poolAt a q).symm
  let b := Table.route facts a.w d.book start rfl bad
  have stop : (r.run c σ).fibres.row (r.run c σ).top = (r.p.full a r.top).row (stamp G σ) :=
    (k.sheet _ k.endAt).retained
  let y := Run.route k facts rfl stop (b.carry bad)
  have greatest (i) (hi : (old G).has i) : i = last G ∨ (old G).lt i (last G) := by
    rcases R5TRPropagate.view G hi with e|⟨j,l,rfl⟩
    · exact .inl e
    exact .inr (prior G _ _)
  exact Join.chain (endHere G) greatest k.beginAt k.first b.first bad (Run.initEq k).symm
    y.last b.clocks.2 b.clocks.1 y.clocks.1 b.support y.support b.pairs y.pairs

variable {r}
theorem exhausted (hm : 2 ≤ m) (pre : r.Prefixes c α (m-1)) {x : M.R} (v : r.p.XAt r.top x) :
    R5TRPropagate.entry R (col f x) (r.p.cursor.atCut r.top x) = R.zero := by
  have d := r.sound.source _ v.1
  obtain ⟨_,_,_,_,e⟩ := R5TRBooks.source f ((domainAt _ _ _ _).mp d).1
  rw [pre.stop _ v,grade,Nat.sub_add_cancel (show 1 ≤ m by omega),R5TRTerminal.exhausted f facts hm e]
  exact R5TRTerminal.end_read facts R _

theorem absentAt (hm : 2 ≤ m) (pre : r.Prefixes c α (m-1)) {x b : M.R}
    (v : (r.p.row a r.top b).has x) : b = absent G := by
  rcases v.2 with ⟨_,eq⟩|⟨_,_,e,_⟩
  · exact eq
  rw [exhausted hm pre v.1,←f.p.zero,←f.p.succ] at e
  exact (G.ar.succ_ne _ e.symm).elim

variable (r)
local notation "freeName" => free G (G.numeral G.zero)
local notation "firstPool" => Page.row (Page.naked a) a (event G G.zero false) freeName

structure End (A : Axis M) where
  closedCmp : M.F
  outer : R5TRTerminal.Body G (R5TRTerminal.forests f) (R5TRTerminal.closed f closedCmp)
  inner : ∀ q, Chosen G a.W.signs (R5TRTerminal.closed f closedCmp) q →
    R5TRTerminal.Body G (R5TRTerminal.selected G (R5TRTerminal.closed f closedCmp) q) firstPool
  naked : (Page.naked a).Adjacent a
  pre : ∃ c, r.Prefixes c (absent G) (m-1)
  next : r.p.Adjacent a
  later : ∀ q, Chosen G a.P r.mothers q →
    R5TRTerminal.Body G (R5TRTerminal.selected G r.mothers q) ((Request.pool a).row q)
  test : ∀ q, Chosen G a.P r.mothers q → ∀ tok, G.edge (tokens a.W a.F) (allSlots G q) tok →
    a.Exit (allSlots G q) tok ∧ ∃ c, r.Tests c (G.pair (allSlots G q) tok) A (m-1)

variable {r} {A : Axis M} (h : r.End A)
include h

theorem survives (hm : 2 ≤ m) : Bad G r.mothers := by
  have bad : Bad G firstPool := R5TRTerminal.startBad f a.w
    (by rw [←Page.rowAt (Page.nakedSound a)]; exact R5TRTerminal.Initial.defined _ _ _)
    ⟨_,R5TRTerminal.closedLow f _,_,a.W.well,fun _ _ => rfl,h.outer,h.inner⟩
  obtain ⟨b,hb,v⟩ := Page.survives (Page.nakedSound a) (Page.nakedTotal a) (Page.nakedStable a)
    h.naked (fun _ hs e => by rw [Table.first hs e]; exact ⟨_,.inr (.inl ⟨_,rfl,rfl⟩),bad⟩) (endHere G)
  obtain ⟨c,p⟩ := h.pre
  obtain ⟨z,_,q,d⟩ := Page.survives r.sound (allTags p) (stable p) h.next (fun s hs e => by
    rw [←(r.first _ hs).resolve_right (fun l => e ⟨_,r.here,l⟩)]
    rw [←r.joinedStart b] at v
    exact ⟨b,hb,v⟩) r.lastAt.mem
  have eq := absentAt hm p (d.1 G.zero)
  rw [eq] at d
  exact ⟨q,d⟩

theorem readback (v : Chosen G a.P r.mothers q) : (Request.pool a).bad q := by
  have l : r.mothers.Defined := by
    rw [mothers,←Page.rowAt r.sound]; exact R5TRTerminal.Initial.defined _ _ _
  exact R5TRTerminal.readback a.w l ((Request.pool a).input.defined a.H q) v.1 (h.later q v)

theorem laws (hm : 2 ≤ m) : LastLaws (readings path) m r.rows := by
  refine ⟨a.price.paid,fun _ v => a.price.support _ (r.sound.source _ v.1.1),?_,survives h hm,
    fun _ v => readback h v,?_,?_,?_⟩
  · change r.mothers.Defined
    rw [mothers,←Page.rowAt r.sound]; exact R5TRTerminal.Initial.defined _ _ _
  · intro q v
    obtain ⟨tok,u,_⟩ := r.token v
    exact ⟨_,(Request.keptAt _ _ _).mpr ⟨tok,rfl,u⟩⟩
  · intro q b v t
    obtain ⟨tok,rfl,u⟩ := (Request.keptAt _ _ _).mp t
    obtain ⟨e,c,g⟩ := h.test q v tok u
    exact r.route v u e g (readback h v)
  intro q b x _ t v
  obtain ⟨tok,rfl,_⟩ := (Request.keptAt _ _ _).mp t
  obtain ⟨c,p⟩ := h.pre
  change ((r.p.full a r.top).row _).has x at v
  rw [Page.fullAt] at v
  exact (notAbsent a.W (stamped a.W _) (absentAt hm p v)).elim
end Span
end
end R5TRAssembly
