import R5TRDictionaryBand
import R5TRCursorTrace
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
namespace R5TRDictionary
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame R5TRReadback
open R5TRAssembly R5TRHigher R5TRHigher.Join R5TRCursor R5TRBooks
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {s : Stage G} {u : Program.State a s} {J : Program a}
  {n : ℕ} {p x y : M.R} {b H i j k : M.N}
variable {c : Codes G} {r t w α : M.R}
open R5TRPropagate (entry)
local notation "pg" => u.r.p
local notation "idx" => u.r.p.cursor.atCut t x

theorem marked (v : Made a n s u c) (e : Adj (pg).axis t r) (rightAt : c.right w = r)
    (hx : (pg).XAt r x) (g : (a.B α).head R x idx k H)
    (z : R5TRRank.level.get R.toRaw H < height G n r) :
    (words G s.colors).has (c.boundary r) ∧
    Hit a n s.colors x idx ((pg).cursor.atCut r x) (c.boundary r) (c.word x idx) (c.colour x idx) := by
  induction v generalizing r t w with
  | origin => exact (e.2.2.1.1 rfl).elim
  | @push n s u c v K pay h ih =>
    let d := setup (a:=a) u.paid pay
    let p := ((program a).slice n s (cutsPaid G _ _ a.w u.paid pay)).page a K
    change Adj (sum G u.r.p.axis p.axis) t r at e
    change (u.r.p.join p).XAt r x at hx
    change (a.B α).head R x ((u.r.p.join p).cursor.atCut t x) k H at g
    change (glue d c).right w = r at rightAt
    change (words G (sum G s.colors (a.rows n s).colors)).has (joinBoundary c r) ∧
      Hit a (n+1) _ x ((u.r.p.join p).cursor.atCut t x) ((u.r.p.join p).cursor.atCut r x)
        (joinBoundary c r) ((glue d c).word x _) (colour a (n+1) x _)
    rcases e.2.1 with ⟨r,m,rfl⟩|⟨r,m,rfl⟩
    · obtain ⟨t,rfl,adj⟩ := priorOld e
      have active := (u.r.p.xLeft p _ _).mp hx
      rw [Page.cutL] at g
      erw [heightL G n r] at z
      obtain ⟨mem,hit⟩ := ih adj (oldEvent rightAt) active g z
      have l := inside g (z.trans_le (bounded v m x).2.2) (bounded v adj.1 x).1
      have o := colourOld v (u.r.sound.source _ active.1) g l
      erw [Page.cutL,Page.cutL,boundaryL,wordOld l,o]
      exact ⟨liftHas mem _,hit.lift _ mem⟩
    have rEq : r = tick G w true := newEvent rightAt
    subst r
    obtain ⟨hw,hit⟩ := identify (L:=s.colors) (H:=(a.rows n s).colors) m
    have pair := (paired (G:=G) (A:=R5TRClock.filter (words G (sum G s.colors (a.rows n s).colors))
      (involves G (a.rows n s).colors)) (q:=w) ⟨hw,hit⟩).leftSide (G:=G) (point G)
    have tEq : t = right G (tick G w false) := priorUnique (u.r.p.join p).paid e (pair.rightSide _)
    subst t
    have sel : G.edge (a.prev s) (R5TRPropagate.last G) x :=
      (u.r.p.xRight p u.r.sound u.r.lastAt (funext fun x => propext (u.out x)) _ m x |>.mp hx).1
    have cut (b : Bool) : (u.r.p.join p).cursor.atCut (right G (tick G w b)) x = d.read (tick G w b) x := by
      rw [Page.cutR]; change ((program a).cursor n s).atCut _ _ = _
      rw [programAt d]; rfl
    erw [cut false] at g
    erw [heightR G n (tick G w true)] at z
    have src := u.r.sound.source _ (u.r.sound.prev _ u.r.lastAt.mem _ ((u.out x).mp sel)).1.1
    obtain ⟨s',b,r,u',l⟩ := R5TRBooks.source f ((domainAt _ _ _ _).mp src).1
    have key : f.At s' b (d.read (tick G w false) x) k H := (R5TRTrack.slot_of_column R facts l _).trans g
    erw [boundaryTick,cut false,cut true,wordNew (d.bounds _ _).1,colourAt u' key]
    exact ⟨hw,localHit v.trace pay sel hw hit rfl g z⟩

theorem towers (h : M.upper x (domain a.W a.F f)) (g : M.upper y (domain a.W a.F f))
    (l : (a.B α).head R x i k H) {q K : M.N} (b : (a.B α).head R y j q K)
    (z : R5TRRank.level.get R.toRaw H < R5TRRank.level.get R.toRaw K) :
    a.D.Lt (Span.key a x i) (Span.key a y j) := by
  obtain ⟨_,_,_,e,p⟩ := R5TRBooks.source f ((domainAt _ _ _ _).mp h).1
  obtain ⟨_,_,_,d,r⟩ := R5TRBooks.source f ((domainAt _ _ _ _).mp g).1
  have a₁ := (R5TRTrack.slot_of_column R facts p i).trans l
  have a₂ := (R5TRTrack.slot_of_column R facts r j).trans b
  exact tower facts (f:=f) a₁ a₂ (Span.keyAt e a₁) (Span.keyAt d a₂) z

theorem ink (v : Made a n s u c) (α : M.R) :
    Run.Ink R (a.B α) (u.r.run c α) a.D (sum G (point G) s.colors) (decode a n) (height G n) := by
  refine ⟨sumPaid G _ _ (pointPaid G) u.paid,least _ _,fun _ _ => order v.trace,?_,
    fun _ _ _ _ _ _ _ _ h g b e => towers h g b e,?_⟩
  · intro r t x k H hr _ _ g l
    exact R5TRTerminal.before_cursor facts (l.trans_le (bounded v hr x).2.1) g
  intro r t x k H hr e rw' hx i g z
  have h := (marked v ⟨e.1,hr,e.2⟩ rw' ((u.r.dom c α _ _).mp hx) g z).2
  exact ⟨h.read,h.push⟩

theorem threshold (v : Made a n s u c) (α : M.R) :
    ∃ decode height, Run.Ink R (a.B α) (u.r.run c α) a.D (sum G (point G) s.colors) decode height :=
  ⟨_,_,ink v α⟩

def Exit (u : Program.State a s) (α : M.R) := ∀ r t z b, Adj u.r.p.axis t r →
  (u.r.p.row a t (R5TRRegistration.stamp G α)).has z →
  (u.r.p.row a r b).has z → (names a.W).lt b (R5TRRegistration.stamp G α) →
  let E := u.r.p.row a r b
  ¬ Bad G E ∨ ∃ v i, Chosen G a.P E v ∧ E.lt z (G.col v i) ∧ a.P.lt z (G.col v i)

theorem tests (real : a.L = R5TRLastWord.L f a.W facts) (tr : (program a).Trace n s u)
    (out : Exit u α) : ∃ c, u.r.Tests c α s.colors n := by
  obtain ⟨c,v⟩ := made tr
  exact ⟨c,v.prefixes α,dictionary real α,threshold v α,
    fun r t z b hr p => out r t z b ⟨p.1,hr,p.2⟩⟩

theorem canonical (real : a.L = R5TRLastWord.L f a.W facts) (tr : (program a).Trace n s u) :
    ∃ c, Made a n s u c ∧ ∀ α, u.r.Prefixes c α n ∧ Span.Dictionary a α ∧
      Run.Ink R (a.B α) (u.r.run c α) a.D (sum G (point G) s.colors) (decode a n) (height G n) ∧
      (u.r.Tests c α s.colors n ↔ Exit u α) := by
  obtain ⟨c,v⟩ := made tr
  refine ⟨c,v,fun α => ⟨v.prefixes α,dictionary real α,ink v α,?_,?_⟩⟩
  · exact fun y r t z b e => y.exit r t z b e.2.1 ⟨e.1,e.2.2⟩
  exact fun out => ⟨v.prefixes α,dictionary real α,threshold v α,
    fun r t z b hr p => out r t z b ⟨p.1,hr,p.2⟩⟩

theorem successor (real : a.L = R5TRLastWord.L f a.W facts) (tr : (program a).Trace n s u)
    (e : Adj (pg).axis t r) (hx : (pg).XAt r x) {d : M.R} (hy : ((pg).row a r d).has y)
    (sx : ((pg).row a t (R5TRRegistration.stamp G α)).has x)
    (sy : ((pg).row a t (R5TRRegistration.stamp G α)).has y)
    (l : (pg).cmp a t y x) : (pg).cmp a r y x := by
  obtain ⟨c,v⟩ := made tr
  have cl := u.r.clock c α (v.prefixes α)
  have lx := u.r.lex c α (dictionary real α)
  have book := letters a.W a.F f facts a.w a.L a.H a.P α a.writes a.price.paid a.tails
  have tags := tagAt a.W a.F f a.w a.cmp a.H a.P α
  exact Run.compareStep cl lx book (ink v α) facts e.2.1 ⟨e.1,e.2.2⟩
    ((u.r.dom c α _ _).mpr hx) ((u.r.dom c α _ _).mpr sx.1) ((u.r.dom c α _ _).mpr hy.1)
    ((u.r.dom c α _ _).mpr sy.1) ((tags _ _ _).mpr sx.2) ((tags _ _ _).mpr sy.2) ((tags _ _ _).mpr hy.2) l
end
end R5TRDictionary
