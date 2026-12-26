import R5TRExtraPropagateRoster
import R5TRExtraStartBase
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
variable {facts : Facts M} (A : Port.R5TRAssembly.Start f facts) (α : M.R)

def table := Core.R5TRBooks.book A.W A.F f A.cmp A.H A.P A.w α

theorem eqTag (h : M.upper x (domain A.W A.F f)) :
    Core.R5TRBooks.Tag f x i b ↔ Tag f x i b := by
  obtain ⟨_,_,v,e⟩ := (domainAt ..).mp h
  simp only [Core.R5TRBooks.Tag,Tag,Core.R5TRSibling.oldAt (Port.R5TRRegistration.chartRegistered A.writes v e)]

theorem rowAt (s b : M.R) : ((table A α).full s).row b =
    ⟨fun x => Member A.W A.F f A.H s x b,Less f A.cmp s⟩ := by
  refine axisEq ?_ (relationAt f A.cmp s b)
  intro x
  dsimp only [table,Core.R5TRBooks.book,Core.R5TRBooks.allRows,Pools.row]
  erw [graphAt]
  · exact and_congr_right fun v => eqTag A v.1
  exact fun b x => (beforeLow A.W A.F f A.w (Term.const _) (Real.const _) (real x)).and
    (Core.R5TRBooks.tagLow f (real x) (posLow f (Real.const _) (real x)) (real b))

theorem actualReads : Reads A.W A.F f A.H (table A α) := by
  refine ⟨rfl,rfl,fun _ _ h v => Core.R5TRBooks.selectedBefore A.chart h v,?_,rowAt A α⟩
  intro s x b
  refine (flipAt G _ _ _).trans ?_
  change (((table A α).full s).row b).has x ↔ _
  rw [rowAt]

def chart := (actualReads A α).chart A.w

theorem roster : Register.Roster (register (chart A α)) (table A α) A.U :=
  (actualReads A α).roster facts (back A.writes) _

theorem laws : (register (chart A α)).Laws A.U :=
  Register.rosterLaws A.w (roster A α)

theorem actualFibre (s : M.R) : (table A α).fibres.row s =
    ((chart A α).pools.row (G.pair s (stamp G α))) := by
  rw [←(chart A α).full,rowAt]
  apply axisEq
  · intro x
    dsimp only [table,Core.R5TRBooks.book,Core.R5TRBooks.fibre,Pools.row]
    erw [graphAt]
    · exact and_congr_right fun v => eqTag A v.1
    exact fun s x => (beforeLow A.W A.F f A.w (Term.const _) (real s) (real x)).and
      (Core.R5TRBooks.tagLow f (real x) (posLow f (real s) (real x)) (Real.const _))
  intro x y
  dsimp only [table,Core.R5TRBooks.book,Core.R5TRBooks.fibre,Pools.row]
  erw [graphAt,(sides G x y).1,(sides G x y).2]
  exact fun s z => lessLow f A.cmp (real s) (G.col_def (real z) (Local.Num.const _))
    (G.col_def (real z) (Local.Num.const _))
end
end R5TRExtraPropagate
