import R5TRPriceLive
import R5TRNestMinimum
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

include facts in
theorem pathPrice (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C P₀) H)
    (sel : Family W H t₀ q)
    (oldPick : Chosen G P₀ (Row W F f C H s₀ α) u)
    (lt : (names W).lt b α) (pick : Chosen G P₀ (Row W F f C H t₀ b) v)
    (hit : Tag f (G.col u i) (cursor t₀ (G.col u i)) b) :
    ∃ j, let r := G.col u i
         let a := G.col v j
         InUnion W H t₀ a ∧ Tag f a (cursor t₀ a) b ∧ b ≠ absent G ∧
         R5TRNest.SenderPath f k q tok r b a ∧ cost f r < cost f a ∧ (P₀).lt r a := by
  have x' := oldPick.1.1 i
  obtain ⟨y,m,g,p⟩ := R5TRNest.senderPath facts c h x'.1.1 x'.2 hit lt sel ⟨v,pick.1⟩
  obtain ⟨j,rfl,strict,l⟩ := senderAt facts c h (here G _ _) m g pick p.earlier
  exact ⟨j,m,g,fun e => liveAncestor facts c x'.1.1 (pick.1.1 j).1.1 p.earlier (e ▸ g),p,strict,l⟩

/-- The data of `One` determine a price comparison on the same walk,
without any assumption on the two words. -/
theorem minimumPrice (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C P₀) H)
    (req : Presentation ((frozen W f facts).rows f 0 (mothers W H)) q)
    (oldPick : Chosen G P₀ (Row W F f C H s₀ α) u)
    (small : Smallest W f t₀ u b) (lt : (names W).lt b α)
    (pick : Chosen G P₀ (Row W F f C H t₀ b) v) :
    ∃ i j, let r := G.col u i
           let a := G.col v j
           Tag f r (cursor t₀ r) b ∧ InUnion W H t₀ a ∧ Tag f a (cursor t₀ a) b ∧
           b ≠ absent G ∧ R5TRNest.SenderPath f k q tok r b a ∧
           cost f r < cost f a ∧ (P₀).lt r a := by
  obtain ⟨i,hit⟩ := small.1
  obtain ⟨j,result⟩ := pathPrice facts c h (selectedFamily h req _ (here G _ _)) oldPick lt pick hit
  exact ⟨i,j,hit,result⟩

end
end R5TRPrice
