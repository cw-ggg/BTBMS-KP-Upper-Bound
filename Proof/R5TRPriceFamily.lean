import R5TRPriceOne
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

/-- The comparison is valid for a single static occurrence with the old
request head. It need not belong to a chosen stream at the preceding cut. -/
theorem requestAt (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C₀ P₀) H)
    (sel : Family W H t₀ q) (caps : Caps W F f facts q tok)
    (dx : M.upper x (domain W F f)) (oldTag : Tag f x (cursor s₀ x) α)
    (hit : Tag f x (cursor t₀ x) b) (lt : (names W).lt b α)
    (pick : Chosen G P₀ (Row W F f C₀ H t₀ b) v) :
    ∃ j, let y := G.col v j
         R5TRNest.SenderPath f k q tok x b y ∧ cost f x < cost f y ∧ (P₀).lt x y ∧
         Lex W f L₀ (x,cursor t₀ x) (y,cursor t₀ y) := by
  obtain ⟨y,m,g,p⟩ := R5TRNest.senderPath facts c h dx oldTag hit lt sel ⟨v,pick.1⟩
  obtain ⟨j,rfl,s,l⟩ := senderAt facts c h (here G _ _) m g pick p.earlier
  exact ⟨j,p,s,l,comparePath facts c caps p dx (pick.1.1 j).1.1 hit g⟩

theorem oneOfFamily (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C₀ P₀) H)
    (sel : ∀ k, Family W H (event G (R.S k) false) q)
    (caps : Caps W F f facts q tok) : One W F f L₀ H P₀ (G.pair q tok) := by
  intro k u b v
  dsimp only
  intro oldPick small lt pick
  obtain ⟨i,hit⟩ := small.1
  have a := oldPick.1.1 i
  obtain ⟨j,_,_,p,l⟩ := requestAt facts c h (sel _) caps a.1.1 a.2 hit lt pick
  exact ⟨i,j,hit,p,l⟩

/-- `q` can present any grade or the full family of slots. Only the
selection of its actual mothers at the end of the first clock is used. -/
theorem oneOfFinal (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C₀ P₀) H)
    (sel : ∀ i, M.upper (Rows.mother G (G.col q i)) (mothers W H))
    (caps : Caps W F f facts q tok) : One W F f L₀ H P₀ (G.pair q tok) := by
  refine oneOfFamily facts c h ?_ caps
  intro k i
  obtain ⟨j,l⟩ := (mothersAt W H _).mp (sel i)
  exact ⟨_,(sides G _ (G.numeral j)).1,(selectedBefore h (endHere G) l).2 _
    (here G _ _) (prior G _ _)⟩

theorem oneOfGrade (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C₀ P₀) H)
    {n : ℕ} {S : M.F} (sub : ∀ p, M.upper p S → M.upper p (mothers W H))
    (req : Presentation ((D₀).rows f n S) q) (caps : Caps W F f facts q tok) :
    One W F f L₀ H P₀ (G.pair q tok) := by
  refine oneOfFinal facts c h ?_ caps
  intro i
  obtain ⟨p,j,x,a,e⟩ := req.1 i
  rw [e,(Rows.fields _ _ _).2]
  exact sub _ a.1

end
end R5TRPrice
