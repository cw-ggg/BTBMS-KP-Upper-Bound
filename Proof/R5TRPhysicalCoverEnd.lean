import R5TRPhysicalCoverPhase
import R5TRNeighborsOrder
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3200
namespace R5TRPhysicalCover
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRNest
open scoped R5WCode
noncomputable section
variable {M : Model} {G : Ground M} {W : Window G} {F : M.F}
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {f : Frame path R} (facts : Facts M)
open R5TRLastWord (rawEq close)
open R5TRSplit (raw owner)
variable {s L D a H J i j k : M.N} {A y u v : M.R}
local notation "D₀" => frozen W f facts
local notation "p₀" => G.col y G.zero

/-- At a discrepancy of two old labels, only the two log indices are needed. -/
def Backed (R : RawModel M.pred) (L D a H J : M.N) :=
  ∀ t i j, raw R H t = R.S (R.S i) → raw R J t = R.S (R.S j) →
    i < j → j < owner R a → ∃ m n, m < L ∧ n < L ∧ i = R.S (idNum R D m) ∧ j = R.S (idNum R D n)

theorem ending (c : Chart G (axis W) (Update f) F) (dy : M.upper y (domain W F f))
    (ly : Logged f y s L D A) (h : (D₀).Whole R p₀ a H u) (w : (D₀).Whole R p₀ a J v)
    (le : Before R H J) (old : Backed R L D a H J) : (D₀).Lt u v := by
  obtain ⟨t,pre,lt⟩ := R5TRNeighbors.discrepancy facts le
  refine ⟨t,fun j l => rawEq f h w (pre j (by rwa [R.less] at l)),
    R5TRNeighbors.rawStrict f facts h w ?_ lt⟩
  intro t i j e g q r
  obtain ⟨m,n,b,d,rfl,rfl⟩ := old t i j e g q r
  have atN {i} (b : i < L) := R5TRLastWord.query facts c ((domainAt W F f _).mp dy).2
    (show Ref f p₀ (R.S (idNum R D i)) (G.col A i) from ⟨_,_,_,_,_,ly.2.1,ly.1,b,rfl,rfl⟩)
  rw [atN b,atN d]
  obtain ⟨_,β,hβ,g⟩ := (domainAt W F f _).mp dy
  rw [ly.2.1] at g
  apply (sorted c β hβ _ _ _ _ g n d).2.2 _
  rw [R.s,R.M.lt_next_iff,R.M.next] at q
  rcases lt_trichotomy m n with l|rfl|l
  · exact l
  · exact (lt_irrefl _ q).elim
  exact (q.not_ge ((ly.1.record facts).increasing facts _ _ l b.le).le).elim

variable {B : Frozen G} {p : M.R}
include f in
theorem beginning (h : B.Whole R p a H u) (w : B.Whole R p a J v)
    (pref : ∀ i, raw R J i ≠ R.zero → raw R H i = raw R J i) : ¬B.Lt u v := by
  rintro ⟨t,_,l⟩
  by_cases z : raw R J t = R.zero
  · rw [close f w z] at l
    exact R5TRPrice.noBeforeStop _ _ l
  rw [rawEq f h w (pref t z)] at l
  exact B.alphabetPaid.order.irrefl _ (by rw [w]; exact B.letterMem ..) l
end
end R5TRPhysicalCover
