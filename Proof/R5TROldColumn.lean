import R5TROldColumnRead
import R5TRAssemblyHigher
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
open R5TRSplit (Current children)
open R5TRAssembly (Start)
variable {w : HasW G} {q tok v u γ : M.R} (facts : Facts M)
local notation "C₀" => R5TRLastWord.C f W facts
local notation "row₀" => firstPool W F f C₀ S
local notation "P₀" => R5TRPrice.price f W F w
local notation "α" => stamp G (G.pair q tok)

theorem bound (chart : Chart G (axis W) (Update f) F)
    (table : Chart G (cells W) (Rule W F f C₀ P₀) S)
    (token : G.edge (tokens W F) q tok) (adm : R5TRBooks.Admits W F f C₀ S start₀ α)
    (cap : OldCovers W F f facts) :
    ∀ γ u x y, Located f q u x → OldPair f γ x y → (row₀ γ).has x → (row₀ γ).has y →
      Below G P₀ (row₀ γ) x y := by
  intro γ u x y loc pair hx _
  exact below facts chart table token adm loc pair hx
    (fun _ _ p h => physicalStrict facts chart cap p hx h)

/-- The existing payment lemma now uses the canonical first pool and
original tie order, with no chosen-column hypothesis. -/
theorem paid (chart : Chart G (axis W) (Update f) F)
    (table : Chart G (cells W) (Rule W F f C₀ P₀) S)
    (token : G.edge (tokens W F) q tok) (adm : R5TRBooks.Admits W F f C₀ S start₀ α)
    (cap : OldCovers W F f facts)
    (past : ¬ Current G v) (symbol : fourth G v = oldSymbol G γ)
    (used : (children f (frozen W f facts) W F q tok w).Used v u) :
    ∃ x, Located f q u x ∧ GoodAt G (row₀ γ) x :=
  oldPay facts chart w token (R5TRLastWord.terminal facts) past symbol
    (bound facts chart table token adm cap γ u) used

theorem earlier (chart : Chart G (axis W) (Update f) F)
    (table : Chart G (cells W) (Rule W F f C₀ P₀) S)
    (token : G.edge (tokens W F) q tok) (adm : R5TRBooks.Admits W F f C₀ S start₀ α)
    (cap : OldCovers W F f facts)
    (past : ¬ Current G v) (symbol : fourth G v = oldSymbol G γ)
    (cmp : Restores f (frozen W f facts) W F q tok v (row₀ γ)) :
    (children f (frozen W f facts) W F q tok w).Earlier v :=
  earlierAt facts w (poolDefined w _ _ _) cmp
    (fun _ => paid facts chart table token adm cap past symbol)

variable {facts} {a : Start f facts} {n : ℕ}
local notation "pool" => firstPool a.W a.F f a.cmp a.H
local notation "price" => R5TRPrice.price f a.W a.F a.w

/-- The old field of the assembly on every family of final mothers,
including requests without a distinct-offers presentation. -/
theorem ofFamily (tail : a.L = R5TRLastWord.L f a.W facts) (rate : a.P = price)
    (family : a.FamilyAt q) (token : G.edge (tokens a.W a.F) q tok)
    (cap : OldCovers a.W a.F f facts) :
    ∀ γ u x y, Located f q u x → OldPair f γ x y → (pool γ).has x → (pool γ).has y →
      Below G price (pool γ) x y := by
  have tab := a.chart
  have kept := R5TRBooks.keepNow a.w a.writes a.chart token (R5TRPropagate.here G G.zero false)
    (a.back family (R5TRPropagate.here G G.zero false))
  unfold Start.cmp
  rw [tail,rate] at tab
  rw [tail]
  exact bound facts a.writes tab token (.inl kept) cap

theorem ofOffers (tail : a.L = R5TRLastWord.L f a.W facts) (rate : a.P = price)
    (inc : ∀ p, M.upper p S → M.upper p a.U) (req : a.Offers n S q)
    (token : G.edge (tokens a.W a.F) q tok) (cap : OldCovers a.W a.F f facts) :
    ∀ γ u x y, Located f q u x → OldPair f γ x y → (pool γ).has x → (pool γ).has y →
      Below G price (pool γ) x y :=
  ofFamily tail rate (a.family inc req) token cap

theorem paidAt (tail : a.L = R5TRLastWord.L f a.W facts) (rate : a.P = price)
    (family : a.FamilyAt q) (token : G.edge (tokens a.W a.F) q tok)
    (cap : OldCovers a.W a.F f facts) (past : ¬ Current G v)
    (symbol : fourth G v = oldSymbol G γ) (used : (a.alphabet q tok).Used v u) :
    ∃ x, Located f q u x ∧ GoodAt G (pool γ) x :=
  oldPay facts a.writes a.w token a.tails past symbol (ofFamily tail rate family token cap γ u) used
end
end R5TROldColumn
