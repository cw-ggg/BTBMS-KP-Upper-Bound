import R5TRRestoreClosed
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TRRestore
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

open R5TRNeighbors
open R5TRPropagate (event limit Table)
variable {f} {tok u v γ α β : M.R}
open R5TRBooks (domain domainAt pos compareAt Lex)
open R5TRLastWord (Reads)
variable (facts : Facts M)
local notation "A" => frozen W f facts
local notation "tag₁" => stamp G (G.pair q tok)
local notation "start₀" => event G G.zero false
local notation "C₁" => R5TRLastWord.C f W facts
local notation "L₁" => R5TRLastWord.L f W facts

open R5TRJoined (closed rate Bounds)
open R5TRAssembly (Start)
variable {S : M.F}
local notation "row₁" => firstPool W F f C₁ S

/-- The two bounds concern the original price axes. No comparison
premises or physical uniqueness assumptions are used. -/
theorem blocks (c : Chart G (axis W) (Update f) F) (w : HasW G)
    (r : Presentation (T f A (axisPaid W) F n) q) (token : G.edge (tokens W F) q tok)
    (cl : ∀ u x y, Located f q u x → ClosedPair f x y → Below G (rate f W) (closed f) x y)
    (old : ∀ γ u x y, Located f q u x → OldPair f γ x y → (row₁ γ).has x → (row₁ γ).has y →
        Below G (R5TRPrice.price f W F w) (row₁ γ) x y) :
    Nonempty (R5TRFibres.Blocks W F f A n (R5TRBooks.relation f C₁ start₀) q tok) := by
  refine ⟨preciseChildren f A W F q tok w,lists facts c w r token,?_⟩
  intro v _
  by_cases h : Current G v
  · refine .inr ⟨firstComparison facts c h,?_⟩
    rintro u ⟨x,e⟩
    exact (signed facts w token (R5TRBooks.relation f C₁ start₀) h ⟨x,oldRep e⟩).2
  left
  apply earlier
  have p := R5TRJoined.pool (f:=f) W facts
  by_cases used : ∃ t, (children f A W F q tok w).Used v t
  · obtain ⟨u,a⟩ := used
    obtain ⟨_,_,_,_,b⟩ := recover facts c w token h a
    rcases b with ⟨symbol,_⟩|⟨γ,symbol,_⟩
    · exact cleared facts c w token p h symbol (fun u x y l pair =>
        ⟨R5TRJoined.member pair,cl u x y l pair⟩) (closedRestores facts c token h)
    exact earlierName facts c w token (R5TRLastWord.terminal facts) h symbol (old γ)
      (restores facts c token h S γ)
  exact ⟨closed f,p.defined,fun x _ t _ a _ _ => (used ⟨t,x,a⟩).elim,fun t a => (used ⟨t,a⟩).elim⟩

theorem split (c : Chart G (axis W) (Update f) F) (w : HasW G)
    (cl : ∀ q, Presentation (T f A (axisPaid W) F n) q →
      ∀ u x y, Located f q u x → ClosedPair f x y → Below G (rate f W) (closed f) x y)
    (old : ∀ q, Presentation (T f A (axisPaid W) F n) q →
      ∀ γ u x y, Located f q u x → OldPair f γ x y → (row₁ γ).has x → (row₁ γ).has y →
        Below G (R5TRPrice.price f W F w) (row₁ γ) x y) :
    R5TRFibres.Split W F f A n (R5TRBooks.relation f C₁ start₀) :=
  fun q r _ t => blocks facts c w r t (cl q r) (old q r)

variable {facts} {a₀ : Start f facts}

/-- Direct connection to the restricted family. Only members of S need bounds. -/
theorem parts (real : a₀.L = R5TRLastWord.L f a₀.W facts)
    (inc : ∀ x, M.upper x S → M.upper x a₀.U)
    (bounds : ∀ q, a₀.Offers n S q → ∀ tok, G.edge (tokens a₀.W a₀.F) q tok →
      Bounds a₀ (rate f a₀.W) (closed f) q) :
    R5TRHigher.Parts a₀.W a₀.F f facts n S a₀.bottomCmp := by
  refine ⟨fun x h => a₀.written x (inc x h),?_⟩
  intro q r tok token
  obtain ⟨cl,old⟩ := bounds q r tok token
  unfold R5TRJoined.row Start.cmp at old
  unfold Start.bottomCmp Start.cmp
  rw [real] at old ⊢
  exact blocks facts a₀.writes a₀.w (a₀.lift inc r) token (fun u x y l z => (cl u x y l z).2) old

/-- Compatibility with the broader original Site relation under an
explicit additional condition on physical mothers. -/
theorem joinedReads (real : a₀.L = R5TRLastWord.L f a₀.W facts)
    (t : G.edge (tokens a₀.W a₀.F) q tok) (h : UniqueMother G q) :
    R5TRJoined.Reads a₀ (closed f) q tok := by
  constructor
  · rw [real]; exact originalFreshRead facts a₀.writes h
  · exact fun _ past _ => closedRestores facts a₀.writes t past
  intro _ past γ _
  unfold R5TRJoined.row Start.cmp
  rw [real]
  exact restores facts a₀.writes t past _ γ
end
end R5TRRestore
