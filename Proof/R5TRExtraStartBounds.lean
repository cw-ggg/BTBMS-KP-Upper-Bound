import R5TRExtraStartPrefix
set_option autoImplicit false
set_option maxHeartbeats 35000000
set_option maxRecDepth 9000
namespace R5TRExtraStart
run_elab do
  liftDecls [`R5TRReselectStart.Port.R5TROldColumn.belowPair,`R5TRReselectStart.Port.R5TRDictionary.tests,
    `R5TRReselectStart.Port.R5TRAssembly.Span.relAt]
    [(`R5TRReselectStart.Port.R5TROldColumn.selectedPrefix,`R5TRExtraStart.selectedPrefix)]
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
local notation "K" => Table.key (G:=G)

theorem readEq (facts : Facts M) (c : Gate f (axis W) F) (h : M.upper x (domain W F f)) :
    Reads f (R5TRSibling.dictionary W f facts) (K x i) y ↔
    Reads f (Core.R5TRFibres.frozen W f facts) (K x i) y := by
  obtain ⟨src,g⟩ := (domainAt ..).mp h
  obtain ⟨_,_,_,e,t⟩ := R5TRBooks.source f src
  rw [onSource e t,onSource e t]
  rw [e,aliasMother] at g
  unfold Frozen.Whole Frozen.letter
  rw [data facts c g]

theorem atCut (facts : Facts M) (c : Gate f (axis W) F) (h : M.upper x (domain W F f))
    (g : M.upper y (domain W F f)) (z : M.R) :
    R5TRBooks.Less f (Core.R5TRLastWord.C f W facts) z x y ↔
      R5TRBooks.Less f (R5TRExtraOrder.cmp f W facts) z x y := by
  obtain ⟨_,r⟩ := readExists (R5TRSibling.dictionary W f facts) h (pos f z x)
  obtain ⟨_,t⟩ := readExists (R5TRSibling.dictionary W f facts) g (pos f z y)
  exact ((Port.R5TRLastWord.onDomain facts c h g z).trans (Core.R5TRLastWord.onReads facts
    ((readEq facts c h).mp r) ((readEq facts c g).mp t))).trans (R5TRExtraOrder.edge facts r t).symm
end
end R5TRExtraStart
