import R5TRAssemblyRequest
import R5TROldColumn
import R5TROldColumnStrict
import R5TROldSteps
import R5TROldSlice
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

/-- Strict first-cut comparison of two actual occurrences. Only the
source of the offer needs to have a write. No selection is needed here. -/
theorem locatedStrict (chart : Chart G (axis W) (Update f) F)
    (token : G.edge (tokens W F) q tok) (loc : Located f q u x) (pair : OldPair f γ x y)
    (dx : M.upper x (R5TRBooks.domain W F f)) (dy : M.upper y (R5TRBooks.domain W F f)) :
    R5TRBooks.Less f C₀ start₀ x y := by
  obtain ⟨s,r,a,e,g,n,Y,ex,ey,lt,above⟩ := oldAbove facts pair
  have h := hosted facts chart token loc pair dx dy ex ey
  exact strictAt facts chart pair dx dy ex ey lt above
    (R5TROldSteps.steps facts h.src h.dst h.limitAt h.inside)
    (R5TROldSlice.slice facts h above)

/-- The `Below` used in `oldPay`, for an admitted request. -/
theorem oldBound (chart : Chart G (axis W) (Update f) F)
    (table : Chart G (cells W) (Rule W F f C₀ P₀) S)
    (token : G.edge (tokens W F) q tok) (adm : R5TRBooks.Admits W F f C₀ S start₀ α) :
    ∀ γ u x y, Located f q u x → OldPair f γ x y → (row₀ γ).has x → (row₀ γ).has y →
      Below G P₀ (row₀ γ) x y := by
  intro γ u x y loc pair hx hy
  exact belowPair facts chart table (familyOfBad chart token adm loc hx) loc pair hx hy
    (locatedStrict facts chart token loc pair hx.1.1 hy.1.1)

variable {facts} {a : Start f facts} {n : ℕ}
local notation "pool" => firstPool a.W a.F f a.cmp a.H
local notation "price" => R5TRPrice.price f a.W a.F a.w

/-- Exact old field of `R5TRJoined.Bounds`, including all-slot families. -/
theorem oldFamily (tail : a.L = R5TRLastWord.L f a.W facts) (rate : a.P = price)
    (family : a.FamilyAt q) (token : G.edge (tokens a.W a.F) q tok) :
    ∀ γ u x y, Located f q u x → OldPair f γ x y → (pool γ).has x → (pool γ).has y →
      Below G price (pool γ) x y := by
  have tab := a.chart
  have kept := R5TRBooks.keepNow a.w a.writes a.chart token (R5TRPropagate.here G G.zero false)
    (a.back family (R5TRPropagate.here G G.zero false))
  unfold Start.cmp
  rw [tail,rate] at tab
  rw [tail]
  exact oldBound facts a.writes tab token (.inl kept)

theorem oldOffers (tail : a.L = R5TRLastWord.L f a.W facts) (rate : a.P = price)
    (inc : ∀ p, M.upper p S → M.upper p a.U) (req : a.Offers n S q)
    (token : G.edge (tokens a.W a.F) q tok) :
    ∀ γ u x y, Located f q u x → OldPair f γ x y → (pool γ).has x → (pool γ).has y →
      Below G price (pool γ) x y :=
  oldFamily tail rate (a.family inc req) token

theorem oldPaid (tail : a.L = R5TRLastWord.L f a.W facts) (rate : a.P = price)
    (family : a.FamilyAt q) (token : G.edge (tokens a.W a.F) q tok)
    (past : ¬ Current G v) (symbol : fourth G v = oldSymbol G γ)
    (used : (a.alphabet q tok).Used v u) :
    ∃ x, Located f q u x ∧ GoodAt G (pool γ) x :=
  oldPay facts a.writes a.w token a.tails past symbol (oldFamily tail rate family token γ u) used

theorem oldEarlier (tail : a.L = R5TRLastWord.L f a.W facts) (rate : a.P = price)
    (family : a.FamilyAt q) (token : G.edge (tokens a.W a.F) q tok)
    (past : ¬ Current G v) (symbol : fourth G v = oldSymbol G γ)
    (cmp : Restores f a.D a.W a.F q tok v (pool γ)) : (a.alphabet q tok).Earlier v :=
  earlierAt facts a.w (poolDefined a.w _ _ _) cmp
    (fun _ => oldPaid tail rate family token past symbol)

/-- For the actual chart the comparison and price equalities are
judgmental, and a selected family has its own issued token. -/
theorem actualBound (f : Frame path R) (facts : Facts M) (w : HasW G) (sch : RealClock.Scheme G) :
    let a := Start.actual f facts w sch
    a.FamilyAt q → ∀ γ u x y, Located f q u x → OldPair f γ x y →
      (firstPool a.W a.F f a.cmp a.H γ).has x → (firstPool a.W a.F f a.cmp a.H γ).has y →
      Below G (R5TRPrice.price f a.W a.F a.w) (firstPool a.W a.F f a.cmp a.H γ) x y := by
  intro a family
  obtain ⟨_,token,_⟩ := R5TRAssembly.Request.grant G a.W a.F (t:=q)
    (fun i => a.written _ (family i))
  exact oldFamily (a:=a) rfl rfl family token
end
end R5TROldColumn
