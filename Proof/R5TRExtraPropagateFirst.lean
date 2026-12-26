import R5TRExtraPropagateKeep
import R5TRExtraBodyBase
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
namespace R5TRExtraPropagate
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks
open R5TRSibling (AtName Chain dictionary)
open R5TRExtraOrder (Back)
open R5WCode
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {F H C : M.F} {W : Window G} {q tok p b d t y x s : M.R} {i j k : M.N}
  {X : Type} {Γ : Ctx M X}

open R5TRExtraStart
variable {facts : Facts M} (A : Port.R5TRAssembly.Start f facts) {α : M.R}
local notation "e₀" => event G G.zero false
local notation "K" => Table.key (G:=G)

/-- 同一个 Gate 的原始图和闭根筛。 -/
def sheet : R5TRExtraBody.Sheet f facts where
  w := A.w
  W := A.W
  F := A.F
  raw := A.writes.choose
  chart := A.writes.choose_spec.choose_spec.1
  sub := fun h g => A.writes.choose_spec.choose_spec.2.1 _ h _ g
  keep := by
    intro s L U V b n E B c hb w p hc z
    have e := A.writes.choose_spec.choose_spec.2.2
    exact (e _ hc _ _ _ _ _).mpr ⟨z,by rw [p]; exact ((e _ hb _ _ _ _ _).mp w).2⟩

theorem atFirst (facts : Facts M) (f : Frame path R) (x : M.R) :
    pos f e₀ x = program pr_skip R (col f x) := by
  rw [finitePos,Ground.zero,f.p.zero,starts R facts]

theorem firstMem (x : M.R) : ((table A α).fibres.row e₀).has x ↔
    Static f x ∧ G.edge A.F (stamp G α) (G.col x G.zero) := by
  rw [actualFibre,←(chart A α).full,rowAt]
  change Member _ _ _ _ _ _ _ ↔ _
  rw [Member,firstBefore A.w,domainAt,atFirst facts]
  constructor
  · rintro ⟨⟨h,b,u,w⟩,⟨_,e⟩|⟨k,J,d,r⟩⟩
    · exact (notAbsent A.W (stamped A.W _) e).elim
    obtain ⟨l,Z,g,y⟩ := (back A.writes).first facts h ⟨u,w⟩
    have z := congrArg R.left (R.succ_injective (d.symm.trans g))
    rw [R.left_pair,R.left_pair] at z
    subst l
    exact ⟨h,by rw [R5TRSibling.oneName f facts r y]; exact w⟩
  rintro ⟨h,w⟩
  obtain ⟨k,J,d,r⟩ := (back A.writes).first facts h ⟨stamped A.W _,w⟩
  exact ⟨⟨h,_,stamped A.W _,w⟩,.inr ⟨k,J,d,r⟩⟩

theorem sameRead (h : M.upper x (domain A.W A.F f)) :
    R5TRLastWord.Reads f (dictionary A.W f facts) (K x i) y ↔
      R5TRLastWord.Reads f A.D (K x i) y := by
  obtain ⟨v,w⟩ := (domainAt ..).mp h
  obtain ⟨s,b,d,e,g⟩ := R5TRBooks.source f v
  rw [R5TRLastWord.onSource e g,R5TRLastWord.onSource e g]
  rw [e,aliasMother] at w
  unfold Frozen.Whole Frozen.letter
  rw [show A.D.data _ = _ from R5TRExtraStart.data facts A.writes w]

/-- 在同一筛后域内，任意裸切上完整词双向对齐。 -/
theorem compareAt (real : A.L = Core.R5TRLastWord.L f A.W facts)
    (h : M.upper x (domain A.W A.F f)) (g : M.upper y (domain A.W A.F f)) (s : M.R) :
    Less f A.cmp s x y ↔ Less f (R5TRExtraOrder.cmp f A.W facts) s x y := by
  have raw {z} (v : M.upper z (domain A.W A.F f)) : M.upper z (domain A.W (sheet A).raw f) := by
    obtain ⟨d,w⟩ := (domainAt ..).mp v
    exact (domainAt ..).mpr ⟨d,(sheet A).written w⟩
  have e := Core.R5TRLastWord.onDomain facts (sheet A).chart (raw h) (raw g) s
  obtain ⟨_,a⟩ := R5TRLastWord.readExists (dictionary A.W f facts) h (pos f s x)
  obtain ⟨_,b⟩ := R5TRLastWord.readExists (dictionary A.W f facts) g (pos f s y)
  unfold Less Port.R5TRAssembly.Start.cmp
  rw [real]
  exact e.trans ((Core.R5TRLastWord.onReads facts ((sameRead A h).mp a) ((sameRead A g).mp b)).trans
    (R5TRExtraOrder.edge facts a b).symm)

open R5TRAssembly.Request (allSlots)
local notation "Q" => allSlots G q
local notation "σ" => G.pair Q tok

theorem poolMem (u : G.edge (tokens A.W A.F) Q tok) (x : M.R) :
    ((R5TRExtraBody.pool (sheet A)).row q).has x ↔ ((table A σ).fibres.row e₀).has x := by
  rw [R5TRExtraBody.poolAt (T:=sheet A) u,firstMem]; rfl

theorem poolCmp (real : A.L = Core.R5TRLastWord.L f A.W facts)
    (h : ((table A α).fibres.row e₀).has x) (g : ((table A α).fibres.row e₀).has y) :
    ((table A α).fibres.row e₀).lt x y ↔ (R5TRExtraBody.row (sheet A) (stamp G α)).lt x y := by
  have dom {z} (u : ((table A α).fibres.row e₀).has z) : M.upper z (domain A.W A.F f) := by
    obtain ⟨d,v⟩ := (firstMem A z).mp u
    exact (domainAt ..).mpr ⟨d,_,stamped A.W _,v⟩
  rw [actualFibre,←(chart A α).full,rowAt]
  refine (compareAt A real (dom h) (dom g) _).trans ?_
  rw [Less,atFirst facts,atFirst facts]; rfl

theorem poolStream (real : A.L = Core.R5TRLastWord.L f A.W facts)
    (u : G.edge (tokens A.W A.F) Q tok) (z : M.R) :
    let B := (R5TRExtraBody.pool (sheet A)).row q
    let T := (table A σ).fibres.row e₀
    Stream G B.has B.lt z ↔ Stream G T.has T.lt z := by
  dsimp only
  have m := poolMem A u
  rw [R5TRExtraBody.poolAt (T:=sheet A) u] at m ⊢
  constructor
  · rintro ⟨h,l⟩
    have v i := (m _).mp (h i)
    exact ⟨v,fun i => (poolCmp A real (v _) (v _)).mpr (l i)⟩
  rintro ⟨h,l⟩
  exact ⟨fun i => (m _).mpr (h i),fun i => (poolCmp A real (h _) (h _)).mp (l i)⟩

theorem poolBad (real : A.L = Core.R5TRLastWord.L f A.W facts)
    (u : G.edge (tokens A.W A.F) Q tok) :
    (R5TRExtraBody.pool (sheet A)).bad q ↔ Bad G ((table A σ).fibres.row e₀) :=
  exists_congr (poolStream A real u)

variable (f facts) (w : HasW G) (sch : RealClock.Scheme G)
local notation "T" => Port.R5TRAssembly.Start.actual f facts w sch

theorem actualBad (u : G.edge (tokens (T).W (T).F) Q tok) :
    (R5TRExtraBody.pool (sheet T)).bad q ↔ Bad G ((table T σ).fibres.row e₀) :=
  poolBad T rfl u
end
end R5TRExtraPropagate
