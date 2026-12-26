import R5TRExtraStartBounds
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000
namespace R5TRExtraStart
run_elab liftDecls [`R5TRFibres.Fields.cover]
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRFibres
open R5TRPropagate (Window event Register)
open R5TRBooks (Picked InUnion cells names namesPaid domainAt)
open Port.R5TRAssembly (Start)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {W : Window G} {F C S : M.F} {P : Axis M} {x y A tag : M.R} {s L U i : M.N}
open R5TRPropagate (Table)
open R5TRBooks (pos domain)
open R5TRLastWord (Reads onSource readExists)
variable {a : Start f facts} {q tok : M.R} {T : Rows G}
open R5TRPropagate (old last)
open R5TRHigher (Run)
open Port.R5TRAssembly (Program)
open Port.R5TRCursor (program)
variable {n : ℕ} {st : Stage G} {u : Program.State a st}
local notation "α" => G.pair q tok
local notation "first₀" => event G G.zero false
local notation "B" => a.B α
local notation "bt" => Core.R5TRFibres.bottom a.W a.F f a.bottomCmp

/-- 普通请求的读回池与整张实写行相同。本引理不适用于全槽行。 -/
theorem ordinaryBottom (r : Presentation T q) (t : G.edge (tokens a.W a.F) q tok) :
    (bt).row q = bottom a q tok := by
  refine axisEq ?_ (fun x y => R5TRBooks.relationAt f a.cmp first₀ q x y)
  intro z
  rw [Core.R5TRFibres.bottomAt _ _ _ _ t,bottomAt]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,v,_⟩
    obtain ⟨_,_,e,_,w,_,d⟩ := (released a.W a.F f _ _).mp v
    obtain ⟨rfl,_⟩ := G.pair_eq e
    exact ⟨d,w⟩
  rintro ⟨d,w⟩
  obtain ⟨p,_,⟨s,L,D,A,E,C,eq,h,pre,sig,step,is⟩,past⟩ := read a.writes (stamped a.W _) w
  rcases past with ⟨_,_,e⟩|⟨b,k,hb,l⟩
  · exact (G.ar.succ_ne _ (G.numeral_inj (G.pair_eq e).1)).elim
  have sent := (R5TRExtraLog.ordinary f r).mp (R5TRExtraLog.dispatchOfStamp f is)
  exact releaseOrigin a.W a.F f facts (p:=p) ((released a.W a.F f _ _).mpr
    ⟨_,p,rfl,⟨b,⟨hb,k⟩,l⟩,w,⟨_,_,_,_,_,_,eq,h,pre,sig,step,.inr ⟨_,rfl,sent⟩⟩,d⟩)

/-- 首切的实际全槽池，包括新增的同层分支。 -/
theorem startEq (h : Core.R5TRFibres.Fields a.W a.F f facts B α) :
    (B).fibres.row first₀ = bottom a q tok := by
  have g := h.book.finite G.zero false
  refine axisEq ?_ ?_
  · intro z
    rw [g.retained,g.full,bottomAt]
    constructor
    · rintro ⟨v,e⟩
      exact ⟨⟨_,h.book.source _ v.1⟩,(Port.R5TRFibres.Fields.firstTag h a.writes v.1).mp ((g.tag _ _ v).mp e)⟩
    rintro ⟨v,e⟩
    have d := h.cover z v e
    have k := (firstDomain B a.w _).mpr d
    exact ⟨k,(g.tag _ _ k).mpr ((Port.R5TRFibres.Fields.firstTag h a.writes d).mpr e)⟩
  intro x y
  rw [g.retained,g.cmp]
  change G.edge a.cmp _ _ ↔ R5TRBooks.Less f a.cmp first₀ x y
  rw [R5TRBooks.Less,R5TRBooks.finitePos,R5TRBooks.finitePos]; rfl

local notation "ft" => Core.R5TRRegistration.fullTarget f (axisPaid a.W) a.F (grade G n)

theorem locate (r : Presentation T q) (cmp : M.F)
    (h : ((ft cmp).row α).has x) : ∃ i, f.Hit (G.col q i) x := by
  obtain ⟨s,L,U,A,l,⟨tag,m,e⟩,v,k,d⟩ := (Port.R5TRRegistration.fullAt (axisPaid a.W) a.writes _ _ _ _).mp h
  obtain ⟨F,_,chart,sub,_⟩ := a.writes
  exact R5TRExtraLog.actualLocate facts chart (paid:=axisPaid a.W) (tok:=tok) (g:=grade G n)
    (cmp:=cmp) r ((R5TRExtraLog.fullAt ..).mpr ⟨s,L,U,A,l,⟨tag,m,sub _ m _ e⟩,v,k,d⟩)

theorem empty (r : a.Offers n S q) (cmp : M.F) (x : M.R) : ¬ ((ft cmp).row α).has x := by
  intro h
  obtain ⟨i,e⟩ := locate (a:=a) (n:=n) r cmp h
  obtain ⟨s,_,_,_,j,_,⟨⟨k,H,v,y⟩,_⟩,_,rfl⟩ := (Port.R5TRRegistration.fullAt (axisPaid a.W) a.writes _ _ _ _).mp h
  exact y (f.strict facts (r.1 i) (f.hitEdge (a.D.sources f n _) (r.1 i) e) ((f.residualAt v _ _).mpr rfl))

/-- 从确实存在的各段账簿接到真实末槽。第零段也可使用单点的旧切轴。 -/
theorem routes (tr : (program a).Trace n st u) (tail : a.L = Core.R5TRLastWord.L f a.W facts)
    (r : a.Offers n (a.mothersOf st) q) (t : G.edge (tokens a.W a.F) q tok)
    (one : a.Exit q tok) (out : Port.R5TRDictionary.Exit u α) (bad : (bt).bad q) :
    Nonempty (R5TRClock.Route G ((bt).row q) ((ft u.r.rel).row α)) := by
  have d := a.fields (a.family (u.r.sub u.projects) r) t one
  obtain ⟨c,y⟩ := Port.R5TRDictionary.tests tail tr out
  have k := u.r.book c _ t rfl d.book y
    (Port.R5TRHigher.eligible a.writes d (u.r.roster c _ u.projects) (D:=a.D) (n:=n) r t)
  have start := (startEq d).trans (ordinaryBottom r t).symm
  let b := Table.route facts a.w d.book start rfl bad
  have endEq : (u.r.run c α).fibres.row (u.r.run c α).top = ((ft u.r.rel).row α) := by
    refine axisEq ?_ ?_
    · intro z
      constructor
      · intro v
        obtain ⟨_,_,_,_,m⟩ := Port.R5TRHigher.Run.endSlot d a.writes k v u.r.rel
        exact (empty r u.r.rel _ m).elim
      exact fun v => (empty r u.r.rel _ v).elim
    intro x y
    have v := k.sheet _ k.endAt
    rw [v.retained,v.cmp]; exact (u.r.relAt _ _ _).symm
  let j := Run.route k facts rfl endEq (b.carry bad)
  have greatest (i) (hi : (old G).has i) : i = last G ∨ (old G).lt i (last G) := by
    rcases R5TRPropagate.view G hi with e|⟨l,v,rfl⟩
    · exact .inl e
    exact .inr (R5TRPropagate.prior G l v)
  exact R5TRHigher.Join.chain (R5TRPropagate.endHere G) greatest k.beginAt k.first b.first bad
    (Run.initEq k).symm j.last b.clocks.2 b.clocks.1 j.clocks.1 b.support j.support b.pairs j.pairs
end
end R5TRExtraStart
