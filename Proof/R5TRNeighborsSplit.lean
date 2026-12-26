import R5TRNeighborsSelected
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
variable {B P : Axis M} {S : M.F} (facts : Facts M)
local notation "T₁" => R5TRLastWord.L f W facts
local notation "start₀" => event G G.zero false
variable {T₀ : M.F}
local notation "cmp₀" => R5TRBooks.compare W f T₀

/-- Strict comparison to be checked on the actual first cursors.
The physical sites and the entire block words are fixed. -/
def FreshRead (W : Window G) (F : M.F) (f : Frame path R) (D : Frozen G)
    (T₀ : M.F) (q tok : M.R) := ∀ a b x y, Current G (price G a) → price G a = price G b →
      Site f D W F q tok a x → Site f D W F q tok b y →
      ∀ i, Words.wins G (colors D) a b i →
      Lex W f T₀ (x,R5TRBooks.pos f start₀ x) (y,R5TRBooks.pos f start₀ y)

theorem firstComparison (facts : Facts M) (w : HasW G) (h : Current G v)
    (cmp : FreshRead W F f D T₀ q tok) :
    (children f D W F q tok w).Preserves v
      ((bottom W F f (R5TRBooks.relation f cmp₀ start₀)).row q) := by
  rintro a b x y u t ⟨i,l⟩
  obtain ⟨e,r⟩ := (represents facts w).mp u
  obtain ⟨g,s⟩ := (represents facts w).mp t
  exact (R5TRBooks.relationAt f cmp₀ start₀ q x y).mpr ((compareAt W f T₀ _ _ _ _).mpr
    (cmp _ _ _ _ (e.symm ▸ h) (e.trans g.symm) r s i l))

local notation "row₁" => firstPool W F f (R5TRLastWord.C f W facts) S

/-- Conditional assembly on the original all-written presentation.
The closed pool, old-pool bounds and physical comparisons remain. -/
theorem split (chart : Chart G (axis W) (Update f) F) (w : HasW G)
    (p : ClosedPool f P B)
    (closed : ∀ q, Presentation (T f (frozen W f facts) (axisPaid W) F n) q →
      ∀ u x y, Located f q u x → ClosedPair f x y → B.has x ∧ Below G P B x y)
    (old : ∀ q, Presentation (T f (frozen W f facts) (axisPaid W) F n) q →
      ∀ γ u x y, Located f q u x → OldPair f γ x y → (row₁ γ).has x → (row₁ γ).has y →
        Below G (R5TRPrice.price f W F w) (row₁ γ) x y)
    (readback : ∀ q, Presentation (T f (frozen W f facts) (axisPaid W) F n) q →
      ∀ tok, G.edge (tokens W F) q tok →
        FreshRead W F f (frozen W f facts) T₁ q tok ∧
        ∀ v, ¬ Current G v →
          (fourth G v = stop G → Restores f (frozen W f facts) W F q tok v B) ∧
          ∀ γ, fourth G v = oldSymbol G γ → Restores f (frozen W f facts) W F q tok v (row₁ γ)) :
    R5TRFibres.Split W F f (frozen W f facts) n (R5TRBooks.relation f (R5TRLastWord.C f W facts) start₀) := by
  intro q r tok token
  let L := children f (frozen W f facts) W F q tok w
  refine ⟨L,actualLists facts chart w r token,?_⟩
  intro v _
  obtain ⟨fresh,prev⟩ := readback q r tok token
  by_cases h : Current G v
  · exact .inr ⟨firstComparison facts w h fresh,fun _ u => (signed facts w token
      (R5TRBooks.relation f (R5TRLastWord.C f W facts) start₀) h u).2⟩
  left
  by_cases used : ∃ t, L.Used v t
  · obtain ⟨u,a⟩ := used
    obtain ⟨_,_,_,_,b⟩ := recover facts chart w token h a
    rcases b with ⟨symbol,_⟩|⟨γ,symbol,_⟩
    · exact cleared facts chart w token p h symbol (closed q r) ((prev v h).1 symbol)
    exact earlierName facts chart w token (R5TRLastWord.terminal facts) h symbol (old q r γ) ((prev v h).2 _ symbol)
  exact ⟨B,p.defined,fun x _ t _ c _ _ => (used ⟨t,x,c⟩).elim,fun t c => (used ⟨t,c⟩).elim⟩
end
end R5TRNeighbors
