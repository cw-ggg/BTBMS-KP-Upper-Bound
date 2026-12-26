import R5TRClosedKeysFrozen
import R5TRClosedGood
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosedKeys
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
open R5TRClosed (pr_norm physicalAddr record firstPool pool)
open R5TRSplit (owner root body piece count raw)
open R5TRClosedList (Live)
open R5TRReadback (Frozen)
open R5TRAssembly (Start)
open R5TRBooks (col)
open R5TRFibres (Static axis)
open R5TRPropagate (limit Table)
open R5TRTerminal (good Read Children)
open R5TRClosed (shortChosen)
variable {f} {s a i b j t k : M.N} {q p x y : M.R} {facts : Facts M} (A : Start f facts)
local notation "freeName" => free G (G.numeral G.zero)

def Alias (s a i : M.N) (y : M.R) := ∃ d,
  y = name G s (addr f s a i) (limit R (headCol f s a i)) d ∧
  G.col (A.D.data (mother G s (addr f s a i) d)) (owner R a) = freeName

theorem issue (h : Live f q s a i) (nz : groupAt f s a i ≠ R.zero) :
    ∃ y, (firstPool A).has y ∧ Alias A s a i y := by
  let c := headCol f s a i
  let b := addr f s a i
  have read := readAt facts h
  obtain ⟨_,_,_,r,split⟩ := R5TRClosed.direct A h.1.1 h.2
  have step : Step f s a b := by
    rcases R5TRClosed.dichotomy facts h.1.1 read (headEq facts h) r with ⟨e,_⟩|st
    · exact (nz ((modeZero facts c).mpr e)).elim
    exact st
  have z : (axis A.W).has freeName := .inl ⟨_,rfl,rfl⟩
  obtain ⟨D,B,log,eq⟩ := beginLog f h.1.1
  rw [←eq] at step
  have zero : (0 : M.N) = G.zero := R.z.symm.trans f.p.zero.symm
  obtain ⟨E,C,g,e,pre,u,w⟩ := addChild facts A.writes z log step (.inl ⟨_,rfl⟩) (.inl ⟨zero,_,rfl⟩)
  let d := data G (R.M.S 0) E C
  let y := name G s b (limit R c) d
  refine ⟨y,(R5TRClosed.memFirst A y).mpr ⟨⟨_,s,b,_,rfl,read⟩,?_⟩,d,rfl,?_⟩
  · rw [show G.col y G.zero = _ from aliasMother G _ _ _ _]; exact w
  rw [←e] at w
  have mem := R5TRNeighbors.atName facts A.writes z w g (R.M.lt_next 0)
  rw [e,←pre.1 0 le_rfl,eq] at mem
  exact mem.trans u

theorem restore (h : Live f q s a i) (al : Alias A s a i y) :
    ∃ v, R5TRLastWord.Reads f A.D (Table.key (G:=G) y (program pr_skip R (col f y))) v ∧
      A.D.Whole R freeName R.zero (norm R (program pr_number R (addr f s a i)) (block f s a i)) v := by
  obtain ⟨d,rfl,g⟩ := al
  let b := addr f s a i
  let c := headCol f s a i
  let y := name G s b (limit R c) d
  have read := readAt facts h
  have stat : Static f y := ⟨_,s,b,_,rfl,read⟩
  obtain ⟨_,_,_,u,w⟩ := R5TRBooks.source f stat
  obtain ⟨rfl,rfl,_,_⟩ := nameInj (show name G _ _ _ _ = _ from u)
  have e := R.succ_injective (w.symm.trans read)
  obtain ⟨v,r,_⟩ := A.D.existsWhole R (mother G s b d) b (block f s a i)
  refine ⟨v,?_,normalizedWhole A h g r⟩
  rw [e]; exact (R5TRLastWord.onSource rfl read).mpr r

variable {A}

theorem firstStrict (w : HasW G) (sch : RealClock.Scheme G)
    (p : Live f q s a i) (r : Live f q t b k) (same : groupAt f s a i = groupAt f t b k)
    (lt : (alphabet f q).lt (code f s a i) (code f t b k))
    (hx : (firstPool (Start.actual f facts w sch)).has x)
    (hy : (firstPool (Start.actual f facts w sch)).has y)
    (u : Alias (Start.actual f facts w sch) s a i x) (v : Alias (Start.actual f facts w sch) t b k y) :
    (firstPool (Start.actual f facts w sch)).lt x y := by
  let T := Start.actual f facts w sch
  have d := ((priority facts p r lt).resolve_left same.not_lt).2.2
  obtain ⟨_,a₁,a₂⟩ := restore T p u
  obtain ⟨_,b₁,b₂⟩ := restore T r v
  exact (R5TRClosed.firstCompare w sch hx hy a₁ b₁).mpr (strictWhole T a₂ b₂ d)

include facts in
theorem isClosed (p : Live f q s a i) (zero : groupAt f s a i = R.zero) : Closed f s (addr f s a i) :=
  ⟨_,readAt facts p,(modeZero facts _).mp zero⟩

include facts in
theorem closedStrict (p : Live f q s a i) (r : Live f q t b k)
    (zp : groupAt f s a i = R.zero) (zr : groupAt f t b k = R.zero)
    (lt : (alphabet f q).lt (code f s a i) (code f t b k)) :
    (pool f).lt (record G s (addr f s a i)) (record G t (addr f t b k)) := by
  have d := ((priority facts p r lt).resolve_left (zp.trans zr.symm).not_lt).2.1 zp
  exact (R5TRClosed.compareAt f (isClosed (facts:=facts) p zp) (isClosed (facts:=facts) r zr)).mpr d
end
end R5TRClosedKeys
