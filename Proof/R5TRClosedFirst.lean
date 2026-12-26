import R5TRClosedOuter
import R5TRAssembly
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosed
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRAlignment.Frame R5TRRegistration R5TRClock
open R5TRSplit (startAt total part)
open R5TRLastWord (trunk)
open R5UpperKernel (weakIndex weak_test)
open R4Validity (enc)
open TBMS.Native (Expr ExprLt)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {X : Type} {Γ : Ctx M X}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {m : ℕ} {path : R5TRClock.Path m G}
  (f : Frame path R)
open R5TRTerminal (forests closed Body Children)
open R5TRReadback (Letters)
open R5TRAssembly (Start Page)
open R5TRFibres (Static axis)
open R5TRPropagate (Window event limit Table)
open R5TRBooks (col pos Tag domain domainAt memHead writtenTag unique)
variable {f} {facts : Facts M} (A : Start f facts) {x y u v : M.R} {s a b c : M.N}
local notation "freeName" => free G (G.numeral G.zero)
local notation "initial" => event G G.zero false

abbrev firstPool := Page.row (Page.naked A) A initial freeName

theorem memFirst (x : M.R) : (firstPool A).has x ↔
    Static f x ∧ G.edge A.F freeName (G.col x G.zero) := by
  rw [firstPool,Page.nakedRow]
  change R5TRBooks.BeforeCut _ _ _ _ _ _ ∧ Tag _ _ _ _ ↔ _
  rw [R5TRBooks.firstBefore A.w]
  have z : (axis A.W).has freeName := .inl ⟨_,rfl,rfl⟩
  constructor
  · rintro ⟨h,t⟩
    obtain ⟨d,β,l,w⟩ := (domainAt A.W A.F f x).mp h
    have e := unique facts (memHead A.W A.F f A.writes h t)
      (memHead A.W A.F f A.writes h (writtenTag facts A.writes d l w))
    exact ⟨d,e.symm ▸ w⟩
  rintro ⟨d,w⟩
  exact ⟨(domainAt A.W A.F f x).mpr ⟨d,_,z,w⟩,writtenTag facts A.writes d z w⟩

theorem inDomain (h : (firstPool A).has x) : M.upper x (domain A.W A.F f) := h.1.1

theorem fromRoot (h : (firstPool A).has x) : ∃ s a b c d,
    Closed f s a ∧ Step f s a b ∧ program pr_column R (R.pair (f.p.stateAt s) b) = R.S c ∧
    x = name G s b (R5TRPropagate.limit R c) d ∧ G.edge A.F freeName (mother G s b d) := by
  obtain ⟨⟨c,s,b,d,rfl,r⟩,w⟩ := (memFirst A x).mp h
  rw [aliasMother] at w
  have z : (axis A.W).has freeName := .inl ⟨_,rfl,rfl⟩
  obtain ⟨p,k,g,ok⟩ := (chartAt A.writes z).mp w
  obtain ⟨t,L,D,B,E,C,rfl,e,_,_,j,_⟩ := g
  obtain ⟨rfl,rfl,rfl⟩ := motherInj e
  have l := unpack f k
  rcases ok with ⟨⟨_,_,_,_,eq⟩,_⟩|⟨β,_,_,lt⟩
  · have a := (dataInj (motherInj eq).2.2).1
    have u : L = 0 := a.trans (f.p.zero.trans R.z)
    clear a
    subst L
    exact ⟨_,_,_,_,_,l.1,j,r,rfl,w⟩
  rcases lt with ⟨_,⟨_,_,e⟩|⟨_,_,k,_⟩⟩|⟨_,⟨_,_,e⟩,_⟩
  · exact (G.ar.succ_ne _ (G.numeral_inj (G.pair_eq e).1)).elim
  · exact (k.1 rfl).elim
  exact (G.ar.succ_ne _ (G.numeral_inj (G.pair_eq e).1)).elim

include facts in
theorem cursor (x : M.R) : pos f initial x = program pr_skip R (col f x) := by
  rw [R5TRBooks.finitePos,Ground.zero,f.p.zero,R5TRPropagate.starts R facts]

theorem issue (cl : Closed f s a) (step : Step f s a b)
    (read : program pr_column R (R.pair (f.p.stateAt s) b) = R.S c) :
    ∃ d, let y := name G s b (R5TRPropagate.limit R c) d
         G.edge A.F freeName (mother G s b d) ∧ (firstPool A).has y ∧ col f y = c ∧
         pos f initial y = program pr_skip R c ∧
         ∀ j v, R5TRLastWord.Reads f A.D (Table.key (G:=G) y j) v ↔
           A.D.Whole R (mother G s b d) b (R5TRLastWord.cutRoot R c j (trunk R (f.p.stateAt s) b)) v := by
  have z : (axis A.W).has freeName := .inl ⟨_,rfl,rfl⟩
  obtain ⟨D,B,log,eq⟩ := beginLog f cl
  rw [←eq] at step
  have zero : (0 : M.N) = G.zero := R.z.symm.trans f.p.zero.symm
  obtain ⟨E,C,_,_,_,_,w⟩ := addChild facts A.writes z log step (.inl ⟨_,rfl⟩) (.inl ⟨zero,_,rfl⟩)
  let y := name G s b (R5TRPropagate.limit R c) (data G (R.M.S 0) E C)
  have d : Static f y := ⟨_,s,b,_,rfl,read⟩
  have mem : (firstPool A).has y := (memFirst A y).mpr ⟨d,by rw [show G.col y G.zero = _ from aliasMother G _ _ _ _]; exact w⟩
  obtain ⟨_,_,_,u,v⟩ := R5TRBooks.source f d
  obtain ⟨rfl,rfl,_,_⟩ := nameInj (show name G _ _ _ _ = _ from u)
  have e := R.succ_injective (v.symm.trans read)
  exact ⟨_,w,mem,e,(cursor (f:=f) (facts:=facts) y).trans (congrArg _ e),
    fun _ _ => R5TRLastWord.onSource rfl read⟩

/-- On the concrete terminal relation the first pool reads the full original
block at the skip cursor, regardless of later selection. -/
theorem firstCompare (w : HasW G) (sch : RealClock.Scheme G)
    (hx : (firstPool (Start.actual f facts w sch)).has x)
    (hy : (firstPool (Start.actual f facts w sch)).has y)
    (rx : R5TRLastWord.Reads f (Start.actual f facts w sch).D
      (Table.key (G:=G) x (program pr_skip R (col f x))) u)
    (ry : R5TRLastWord.Reads f (Start.actual f facts w sch).D
      (Table.key (G:=G) y (program pr_skip R (col f y))) v) :
    (firstPool (Start.actual f facts w sch)).lt x y ↔ (Start.actual f facts w sch).D.Lt u v := by
  let T := Start.actual f facts w sch
  rw [←cursor (f:=f) (facts:=facts)] at rx ry
  exact (R5TRLastWord.onDomain facts T.writes (inDomain T hx) (inDomain T hy) initial).trans
    (R5TRLastWord.onReads facts rx ry)
end
end R5TRClosed
