import R5TROldColumnBound
import R5TROldColumnAlias
import R5TRPriceCover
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
open R5TRPrice (Cover Legal)
open R5TRBooks (bare lexStep compareAt)
open R5TRLastWord (Reads readExists onDomain onReads)
open R5TRPropagate (Table)
variable {u v γ : M.R} (facts : Facts M)
local notation "D₀" => frozen W f facts
local notation "C₀" => R5TRLastWord.C f W facts
local notation "row₀" => firstPool W F f C₀ S
local notation "cursor" => R5TRBooks.pos f start₀
local notation "K" => Table.key (G:=G)

/-- Several same-exit comparisons can be composed in one internal sequence.
Each step retains its own distance. -/
def Chain (D : Frozen G) (R : RawModel M.pred) (u v : M.R) := ∃ z n,
  G.col z G.zero = u ∧ G.col z (G.succ n) = v ∧
  (∀ j, j ≤ G.succ n → Legal D (G.col z j)) ∧
  ∀ j, j ≤ n → ∃ d, Cover D R d (G.col z j) (G.col z (G.succ j))

include facts f in
theorem chainStrict {D : Frozen G} (h : Chain D R u v) : D.Lt u v := by
  obtain ⟨z,n,rfl,rfl,mem,caps⟩ := h
  have succ (j : M.N) : G.succ j = R.M.S j := by rw [Ground.succ,f.p.succ,R.s]
  have mono {j : M.N} (l : j ≤ n) : G.succ j ≤ G.succ n := by
    rw [succ,succ]; exact (R.M.next _ _).mpr (R.M.lt_next_iff.mpr l)
  have step {j} (l : j ≤ n) : D.Lt (G.col z j) (G.col z (G.succ j)) := by
    obtain ⟨_,cover⟩ := caps j l
    exact cover.strict facts f (mem j (by rw [succ]; exact l.trans (R.M.lt_next _).le))
      (mem _ (mono l))
  have low : Simple (numCtx M) (fun j => j ≤ n → D.Lt (G.col z G.zero) (G.col z (G.succ j))) := by
    simp only [←not_lt,←R.less]
    exact ((Local.Num.const n).lt (num (numId M))).neg.imp
      ((Real.const _).binary (G.col_def (Real.const z) ((num (numId M)).next G)) D.ltLow)
  refine G.induction low (fun l => step l) ?_ n le_rfl
  intro j ih l
  have prev : j ≤ n := ((R.M.next _ _).mp (by rw [←succ]; exact l)).le
  have zero : G.zero ≤ G.succ n := by rw [Ground.zero,f.p.zero,R.z]; exact R.M.zero _
  exact (R5TRPrice.lexOrder D).trans _ _ _ (mem _ zero) (mem _ (mono prev)) (mem _ (mono l))
    (ih prev) (step l)

/-- Only physical readouts occur in this hypothesis. It does not contain
selection bits, a price, goodness, or a comparison in a first row. -/
def OldCovers (W : Window G) (F : M.F) (f : Frame path R) (facts : Facts M) :=
  ∀ γ x y, OldPair f γ x y → M.upper x (R5TRBooks.domain W F f) →
    M.upper y (R5TRBooks.domain W F f) →
    ¬(bare f (x,R5TRBooks.pos f start₀ x) ∧ ¬bare f (y,R5TRBooks.pos f start₀ y)) →
    ∀ u v, Reads f (frozen W f facts) (K x (R5TRBooks.pos f start₀ x)) u → Reads f (frozen W f facts) (K y (R5TRBooks.pos f start₀ y)) v →
      (∃ d, Cover (frozen W f facts) R d u v) ∨ Chain (frozen W f facts) R u v

theorem bareStrict (chart : Chart G (axis W) (Update f) F)
    (hx : (row₀ γ).has x) (hy : (row₀ γ).has y)
    (bareHead : bare f (x,cursor x) ∧ ¬bare f (y,cursor y)) : (row₀ γ).lt x y := by
  exact (compareAt W f (R5TRLastWord.L f W facts) _ _ _ _).mpr
    ((lexStep facts).mpr (.inl ⟨_,_,memHead W F f chart hx.1.1 hx.2,
      memHead W F f chart hy.1.1 hy.2,.inr ⟨rfl,.inl bareHead⟩⟩))

theorem physicalStrict (chart : Chart G (axis W) (Update f) F)
    (cap : OldCovers W F f facts) (pair : OldPair f γ x y)
    (hx : (row₀ γ).has x) (hy : (row₀ γ).has y) : (row₀ γ).lt x y := by
  by_cases b : bare f (x,cursor x) ∧ ¬bare f (y,cursor y)
  · exact bareStrict facts chart hx hy b
  obtain ⟨u,r⟩ := readExists D₀ hx.1.1 (cursor x)
  obtain ⟨v,t⟩ := readExists D₀ hy.1.1 (cursor y)
  apply (onDomain facts chart hx.1.1 hy.1.1 start₀).mpr
  apply (onReads facts r t).mpr
  rcases cap _ _ _ pair hx.1.1 hy.1.1 b u v r t with ⟨_,h⟩|h
  · exact h.strict facts f (R5TRLastWord.mem r) (R5TRLastWord.mem t)
  exact chainStrict (f:=f) facts h

variable {w : HasW G} {q : M.R}
local notation "P₀" => R5TRPrice.price f W F w

/-- It suffices to compare just the two occurrences returned by `recover`.
The test does not depend on a representative of the chosen column. -/
theorem belowPair (chart : Chart G (axis W) (Update f) F)
    (table : Chart G (cells W) (Rule W F f C₀ P₀) S)
    (moms : Bad G (row₀ γ) → R5TRBooks.Family W S start₀ q)
    (loc : Located f q u x) (pair : OldPair f γ x y)
    (hx : (row₀ γ).has x) (hy : (row₀ γ).has y) (lt : (row₀ γ).lt x y) :
    Below G P₀ (row₀ γ) x y := by
  intro v chosen
  obtain ⟨j,same,twin,_⟩ := matchColumn facts chart table (moms ⟨v,chosen.1⟩) loc pair hx chosen
  exact ⟨j,same,twin.transport facts chart hx hy (chosen.1.1 j) lt⟩

theorem bareBelow (chart : Chart G (axis W) (Update f) F)
    (table : Chart G (cells W) (Rule W F f C₀ P₀) S)
    (moms : R5TRBooks.Family W S start₀ q)
    (loc : Located f q u x) (pair : OldPair f γ x y)
    (hx : (row₀ γ).has x) (hy : (row₀ γ).has y)
    (head : bare f (x,cursor x) ∧ ¬bare f (y,cursor y)) :
    Below G P₀ (row₀ γ) x y :=
  belowPair facts chart table (fun _ => moms) loc pair hx hy (bareStrict facts chart hx hy head)
end
end R5TROldColumn
