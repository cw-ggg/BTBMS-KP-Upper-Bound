import R5TRPriceFamily
import R5TRPriceFit
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRPrice
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks
open scoped R5WCode
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {X : Type} {Γ : Ctx M X}
  {W : Window G} {F H C : M.F} {P : Axis M} {x y z q tok t : M.R}
variable {v b u : M.R} {L : M.F} {w : HasW G}
variable {k i : M.N} (facts : Facts M)
local notation "P₀" => price f W F w
local notation "α" => stamp G (G.pair q tok)
local notation "s₀" => event G k true
local notation "t₀" => event G (R.S k) false
local notation "cursor" => R5TRBooks.pos f
local notation "D₀" => frozen W f facts
local notation "C₀" => R5TRLastWord.C f W facts
local notation "L₀" => R5TRLastWord.L f W facts
open R5TRLastWord (Reads readExists)

/-- The previous request head alone suffices for the sender alternative.
Neither a grade-zero presentation nor membership in an old bad stream is needed. -/
theorem requestSender (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C₀ P₀) H)
    (sel : Family W H t₀ q) (caps : Caps W F f facts q tok)
    (dx : M.upper x (domain W F f)) (oldTag : Tag f x (cursor s₀ x) α)
    (hit : Tag f x (cursor t₀ x) b) (lt : (names W).lt b α) :
    (book W F f C₀ H P₀ w (G.pair q tok)).Sender t₀ x b := by
  change ¬Bad G ((allRows W F f C₀ H w t₀).row b) ∨
    ∃ u i, Chosen G P₀ ((allRows W F f C₀ H w t₀).row b) u ∧
      ((allRows W F f C₀ H w t₀).row b).lt x (G.col u i) ∧ (P₀).lt x (G.col u i)
  rw [allAt]
  by_cases bad : Bad G (Row W F f C₀ H t₀ b)
  · have low : (Row W F f C₀ H t₀ b).Defined := by
      rw [←readInput W F f w C₀]; exact (input W F f C₀ w).defined _ _
    obtain ⟨v,g,_⟩ := chooseBad G P₀ _ (paid f W F w) low (fun _ a => a.1.1) bad
    obtain ⟨j,_,_,p,l⟩ := requestAt facts c h sel caps dx oldTag hit lt g
    exact .inr ⟨v,j,g,(compareAt W f L₀ x _ _ _).mpr l,p⟩
  exact .inl bad

theorem requestGood (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C₀ P₀) H)
    (sel : Family W H t₀ q) (caps : Caps W F f facts q tok)
    (oldTag : Tag f x (cursor s₀ x) α)
    (hit : (Row W F f C₀ H t₀ b).has x) (lt : (names W).lt b α) :
    GoodAt G (Row W F f C₀ H t₀ b) x := by
  have send := requestSender facts c h sel caps hit.1.1 oldTag hit.2 lt
  unfold Table.Sender at send
  dsimp only [book] at send
  rw [allAt] at send
  rcases send with no|⟨v,j,g,l,p⟩
  · exact ⟨hit,fun ⟨q,r,_⟩ => no ⟨q,r⟩⟩
  refine cheaper g hit l p ?_
  intro x y z _ _ _ l m
  exact (compareAt W f L₀ x _ z _).mpr (lexTrans facts (R5TRLastWord.terminal facts)
    ((compareAt W f L₀ x _ y _).mp l) ((compareAt W f L₀ y _ z _).mp m))

variable {j : M.N}
local notation "K" => Table.key (G:=G)

/-- Arbitrary higher cursors. Only the original words may witness a
cover. The physical ancestry is used independently to pay for the same pair. -/
theorem atHeads (c : Chart G (axis W) (Update f) F)
    (dx : M.upper x (domain W F f)) (dy : M.upper y (domain W F f))
    (tx : Tag f x i b) (ty : Tag f y j b) (anc : Ancestor f x y)
    (cap : ¬(bare f (x,i) ∧ ¬bare f (y,j)) → ∀ s r a e g,
      G.col x G.zero = mother G s r e → G.col y G.zero = mother G s a g →
      ∀ u v, Reads f D₀ (K x i) u → Reads f D₀ (K y j) v →
        Cover D₀ R (sub R (program pr_number R r) (program pr_number R a)) u v) :
    G.edge C₀ (K x i) (K y j) ∧ cost f x < cost f y ∧ (P₀).lt x y := by
  have a := memHead W F f c dx tx
  have g := memHead W F f c dy ty
  refine ⟨?_,anc.strict facts,anc.priceLt facts W F w⟩
  by_cases h : bare f (x,i) ∧ ¬bare f (y,j)
  · exact (compareAt W f L₀ x i y j).mpr ((lexStep facts).mpr (.inl ⟨_,_,a,g,.inr ⟨rfl,.inl h⟩⟩))
  obtain ⟨u,r⟩ := readExists D₀ dx i
  obtain ⟨v,s⟩ := readExists D₀ dy j
  obtain ⟨_,_,_,_,_,_,_,ex,_,_,_,ey⟩ := anc
  have t := cap h _ _ _ _ _ ex ey u v r s
  exact (R5TRLastWord.agreement facts c dx dy a g).mpr ((R5TRLastWord.onReads facts r s).mpr
    (t.strict facts f (R5TRLastWord.mem r) (R5TRLastWord.mem s)))

open R5TRHigher (Run)
variable {T : Run G} {s : M.R}
local notation "B₀" => book W F f C₀ H P₀ w (G.pair q tok)
local notation "E₀" => Pools.row (Run.full T s) b

/-- A higher cut needs a selected ancestor on the given full row, with
its physical cover at these cursors. No price or comparison is assumed. -/
theorem runSender (c : Chart G (axis W) (Update f) F) (sheet : Run.Sheet R B₀ T s)
    (hx : (E₀).has x)
    (reach : ∀ v, Chosen G P₀ E₀ v → ∃ i, let y := G.col v i
      Ancestor f x y ∧ (¬(bare f (x,T.cut s x) ∧ ¬bare f (y,T.cut s y)) → ∀ t r a e g,
      G.col x G.zero = mother G t r e → G.col y G.zero = mother G t a g →
      ∀ u v, Reads f D₀ (K x (T.cut s x)) u → Reads f D₀ (K y (T.cut s y)) v →
        Cover D₀ R (sub R (program pr_number R r) (program pr_number R a)) u v)) :
    Run.Sender B₀ T s x b := by
  by_cases bad : Bad G E₀
  · have low : (E₀).Defined := (T.full s).input.defined H b
    have src (y) (a : (E₀).has y) : M.upper y (domain W F f) ∧ Tag f y (T.cut s y) b := by
      obtain ⟨h,l⟩ := (sheet.full _ _).mp a
      exact ⟨h.1.1,(tagAt W F f w C₀ H P₀ (G.pair q tok) _ _ _).mp ((sheet.tag _ _ h).mp l)⟩
    obtain ⟨v,g,_⟩ := chooseBad G P₀ _ (paid f W F w) low (fun _ h => (src _ h).1) bad
    obtain ⟨i,anc,t⟩ := reach v g
    have a := src x hx
    have d := src _ (g.1.1 i)
    obtain ⟨l,_,p⟩ := atHeads (w:=w) facts c a.1 d.1 a.2 d.2 anc t
    exact .inr ⟨v,i,g,(sheet.cmp _ _ b).mpr l,p⟩
  exact .inl bad

end
end R5TRPrice
