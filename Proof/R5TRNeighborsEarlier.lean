import R5TRNeighborsPay
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TRNeighbors
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open R5TRSplit
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window)
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) {D : Frozen G}
  {W : Window G} {F : M.F} {p q x y : M.R} {n : ℕ} {i a H b J j l r k s t d z : M.N}

variable {f} {A tag : M.R} {L U : M.N}
open R5TRPrice (cost costAt history dropAt)
variable {tok u v γ : M.R}
open R5TRPropagate (event)
open R5TRBooks (Lex Terminal compareAt lexTrans)
variable {B P : Axis M} {S T₀ : M.F}

/-- The comparison is between physical witnesses of the two price
claims. The representative of an older block is still the offer and rank. -/
def Restores (f : Frame path R) (D : Frozen G) (W : Window G) (F : M.F) (q tok v : M.R)
    (B : Axis M) := ∀ a b t u x y, price G a = v → price G b = v →
      Site f D W F q tok a t → Site f D W F q tok b u →
      Located f q t x → Located f q u y → B.has x → B.has y →
      ∀ i, Words.wins G (colors D) a b i → B.lt x y

theorem earlierAt (facts : Facts M) (w : HasW G) (d : B.Defined)
    (cmp : Restores f D W F q tok v B)
    (cover : ∀ u, (children f D W F q tok w).Used v u →
      ∃ x, Located f q u x ∧ GoodAt G B x) :
    (children f D W F q tok w).Earlier v := by
  apply earlier G B _ w d (locatedLow f q) cover
  rintro a b t u x y l r ⟨i,h⟩ l₁ l₂ hx hy
  obtain ⟨ea,sa⟩ := (represents facts w).mp l
  obtain ⟨eb,sb⟩ := (represents facts w).mp r
  exact cmp _ _ _ _ _ _ ea eb sa sb l₁ l₂ hx hy i h

structure ClosedPool (f : Frame path R) (P B : Axis M) : Prop where
  defined : B.Defined
  trans : Transitive B
  paid : Paid P
  sub : ∀ x, B.has x → P.has x
  rate : ∀ a b, B.has a → B.has b → cost f a < cost f b → P.lt a b

theorem cleared (facts : Facts M) (chart : Chart G (axis W) (Update f) F)
    (w : HasW G) (token : G.edge (tokens W F) q tok) (p : ClosedPool f P B)
    (past : ¬ Current G v) (symbol : fourth G v = stop G)
    (bound : ∀ u x y, Located f q u x → ClosedPair f x y → B.has x ∧ Below G P B x y)
    (cmp : Restores f (frozen W f facts) W F q tok v B) :
    (children f (frozen W f facts) W F q tok w).Earlier v := by
  apply earlierAt facts w p.defined cmp
  intro u used
  obtain ⟨x,y,loc,l,h⟩ := recover facts chart w token past used
  rcases h with ⟨_,z⟩|⟨_,e,_⟩
  · obtain ⟨a,b⟩ := bound _ _ _ loc z
    exact ⟨x,loc,paidBy p.defined p.trans p.paid p.sub p.rate a l b⟩
  exact (apart G _ _ (symbol.symm.trans e)).elim

local notation "row₁" => firstPool W F f (R5TRBooks.compare W f T₀) S

theorem earlierName (facts : Facts M) (chart : Chart G (axis W) (Update f) F)
    (w : HasW G) (token : G.edge (tokens W F) q tok) (term : Terminal W f T₀)
    (past : ¬ Current G v) (symbol : fourth G v = oldSymbol G γ)
    (bound : ∀ u x y, Located f q u x → OldPair f γ x y → (row₁ γ).has x → (row₁ γ).has y →
      Below G (R5TRPrice.price f W F w) (row₁ γ) x y)
    (cmp : Restores f (frozen W f facts) W F q tok v (row₁ γ)) :
    (children f (frozen W f facts) W F q tok w).Earlier v :=
  earlierAt facts w (poolDefined w _ _ _) cmp
    (fun u => oldPay facts chart w token term past symbol (bound u))
end
end R5TRNeighbors
