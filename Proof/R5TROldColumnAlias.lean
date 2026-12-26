import R5TROldColumnMatch
import R5TRLastWord
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TROldColumn
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRFibres R5TRNeighbors
open R5TRPropagate (Window event Register)
open R5TRBooks (Picked InUnion Rule cells names namesPaid read domainAt memHead writtenTag)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {W : Window G} {F C S : M.F} {P : Axis M} {x y A tag : M.R} {s L U i : M.N}
local notation "start₀" => event G G.zero false
open R5TRLastWord (Reads readExists onDomain onReads onSource)
open R5TRPropagate (Table)
variable {z u γ : M.R} (facts : Facts M)
local notation "D₀" => frozen W f facts
local notation "C₀" => R5TRLastWord.C f W facts
local notation "row₀" => firstPool W F f C₀ S
local notation "cursor" => R5TRBooks.pos f start₀
local notation "K" => Table.key (G:=G)

theorem SameLog.refs (e : SameLog R G y z) (k : M.N) (d : M.R) :
    Ref f (G.col y G.zero) k d ↔ Ref f (G.col z G.zero) k d := by
  obtain ⟨s,n,U,A,D,B,ey,ez,p⟩ := e
  constructor
  · rintro ⟨_,_,_,_,i,h,l,t,rfl,rfl⟩
    obtain ⟨rfl,_,g⟩ := motherInj (ey.symm.trans h)
    obtain ⟨rfl,rfl,rfl⟩ := dataInj g
    exact ⟨_,_,_,_,i,ez,l.prefix le_rfl p,t,by rw [p.1 i t.le],p.2 _ t⟩
  rintro ⟨_,_,_,_,i,h,l,t,rfl,rfl⟩
  obtain ⟨rfl,_,g⟩ := motherInj (ez.symm.trans h)
  obtain ⟨rfl,rfl,rfl⟩ := dataInj g
  exact ⟨_,_,_,_,i,ey,l.prefix le_rfl ⟨fun j t => (p.1 j t).symm,
    fun j t => (p.2 j t).symm⟩,t,by rw [p.1 i t.le],(p.2 _ t).symm⟩

theorem SameLog.lookup (e : SameLog R G y z) :
    (D₀).data (G.col y G.zero) = (D₀).data (G.col z G.zero) := by
  have use (b) : All W f b ((D₀).data b) :=
    ((binary_family G (allLow W f)).choose_spec b _).mp ((D₀).single b).choose_spec.1
  apply (allSingle W f facts _).unique (use (G.col y G.zero))
  unfold All R5TRFibres.Query
  simp only [e.refs (f:=f)]
  exact use _

/-- Changing a log tail does not change the full frozen word. -/
theorem SameLog.read (e : SameLog R G y z) (hy : Static f y) (hz : Static f z)
    (r : Reads f D₀ (K y (cursor y)) u) : Reads f D₀ (K z (cursor z)) u := by
  have lookup := e.lookup (f:=f) (W:=W) facts
  obtain ⟨_,_,_,_,_,_,a,b,p⟩ := e
  rw [p.1 _ le_rfl] at b
  obtain ⟨_,_,_,ey,cy⟩ := R5TRBooks.source f hy
  obtain ⟨_,_,_,ez,cz⟩ := R5TRBooks.source f hz
  have first := (congrArg (fun t => G.col t G.zero) ey).trans (aliasMother G _ _ _ _)
  have second := (congrArg (fun t => G.col t G.zero) ez).trans (aliasMother G _ _ _ _)
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (first.symm.trans a)
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (second.symm.trans b)
  have c := R.succ_injective (cy.symm.trans cz)
  rw [a,b] at lookup
  rw [onSource ey cy] at r
  rw [onSource ez cz]
  intro i
  rw [r i,R5TRBooks.finitePos,R5TRBooks.finitePos,c]
  unfold Frozen.letter
  rw [lookup]

theorem SameLog.transport (chart : Chart G (axis W) (Update f) F)
    (e : SameLog R G y z) (hx : (row₀ γ).has x) (hy : (row₀ γ).has y) (hz : (row₀ γ).has z)
    (less : (row₀ γ).lt x y) : (row₀ γ).lt x z := by
  obtain ⟨_,a⟩ := readExists D₀ hx.1.1 (cursor x)
  obtain ⟨_,b⟩ := readExists D₀ hy.1.1 (cursor y)
  have c := e.read facts ((domainAt W F f _).mp hy.1.1).1 ((domainAt W F f _).mp hz.1.1).1 b
  exact (onDomain facts chart hx.1.1 hz.1.1 start₀).mpr ((onReads facts a c).mpr
    ((onReads facts a b).mp ((onDomain facts chart hx.1.1 hy.1.1 start₀).mp less)))
end
end R5TROldColumn
