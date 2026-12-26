import R5TRCapSliceTransfer
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000
namespace R5TRCapSlice
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRNest
open R5TRPhysicalCover
open R5TRLastWord (block)
open scoped R5WCode
noncomputable section
variable {M : Model} {G : Ground M} {W : Window G} {F : M.F}
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {f : Frame path R} (facts : Facts M)
variable {s r a k n Y : M.N} {x y b q tok : M.R}
local notation "pos₁" => R5TRBooks.pos f (event G (R.S k) false)
local notation "dist" => sub R (program pr_number R r) (program pr_number R a)
local notation "X₀" => block f s r (col f x) (pos₁ x)
local notation "Y₀" => block f s a (col f y) (pos₁ y)
local notation "state" => f.p.stateAt s
local notation "N" => R.S (R.S k)
local notation "cap₀" => capped R state r N a
local notation "P" => R5TRPhysicalCover.phase R cap₀ a (pos₁ y)
local notation "sc₀" => Scene W f facts k x y b s r a

theorem pieces (sc : sc₀) (above : Above R state r N a n Y) :
    ∃ z m, Pieces R state Y Y₀ (P n) z m := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ly,pre,_,rfl,_,_,_,_,_,_,_,_,_,term,_,_,_,
    ⟨_,_,_,le,_,atH,inside⟩,_⟩ := sc
  have src := ly.2.2
  rw [pre.1 _ le_rfl] at src
  exact terminalCut facts src atH le inside term above.1

theorem slice (sc : sc₀) (above : Above R state r N a n Y) :
    R5TRPhysicalCover.Slice R state Y Y₀ (P n) := by
  obtain ⟨_,_,h⟩ := pieces facts sc above
  exact h.slice facts

theorem strict (sc : sc₀) (above : Above R state r N a n Y) : Before R Y₀ (P n) :=
  cancel facts above.2 (slice facts sc above) (((R5TRLastWord.measure R facts _ _ _ R.zero).2.2.1).trans
    (openingPhase facts R _ _ _ _).symm)

include facts in
/-- A strict forest comparison cannot alone justify a prescribed pair of equal blocks. -/
theorem noEqualSlice {E Y : M.N} (lt : Before R E Y) (V : M.N) :
    ¬R5TRPhysicalCover.Slice R E Y V V := by
  intro sl
  obtain ⟨_,_,h⟩ := R5TRNeighbors.discrepancy facts (cancel facts lt sl rfl)
  exact (lt_irrefl _ h)

def StepAt (b : M.R) :=
  Scene W f facts k x y b s r a →
    ¬(bare f (x,pos₁ x) ∧ ¬bare f (y,pos₁ y)) →
    ∀ n Y, Above R state r N a n Y → (∃ z, Fits R X₀ Y₀ z) →
      ∃ z, Fits R X₀ Y₀ z ∧ Steps R cap₀ a (pos₁ y) dist (program pr_size R z) Y₀ n

def SupportAt (b : M.R) :=
  Scene W f facts k x y b s r a →
    ¬(bare f (x,pos₁ x) ∧ ¬bare f (y,pos₁ y)) →
      ∃ L D A, Logged f y s L D A ∧ Support R L D a Y₀

theorem projectAt
    (st : StepAt (W:=W) (f:=f) (k:=k) (x:=x) (y:=y) (s:=s) (r:=r) (a:=a) facts b)
    (su : SupportAt (W:=W) (f:=f) (k:=k) (x:=x) (y:=y) (s:=s) (r:=r) (a:=a) facts b) :
    ProjectAt (W:=W) (f:=f) (k:=k) (x:=x) (y:=y) (s:=s) (r:=r) (a:=a) facts b := by
  intro sc nb n Y above fit
  obtain ⟨z,fit,step⟩ := st sc nb n Y above fit
  obtain ⟨L,D,A,log,supp⟩ := su sc nb
  exact ⟨L,D,A,z,log,fit,step,slice facts sc above,supp⟩

theorem caps (c : Chart G (axis W) (Update f) F)
    (st : ∀ k x y b s r a, StepAt (W:=W) (f:=f) (k:=k) (x:=x) (y:=y) (s:=s) (r:=r) (a:=a) facts b)
    (su : ∀ k x y b s r a, SupportAt (W:=W) (f:=f) (k:=k) (x:=x) (y:=y) (s:=s) (r:=r) (a:=a) facts b) :
    R5TRPrice.Caps W F f facts q tok :=
  R5TRPhysicalCover.caps facts c (fun k x y b s r a =>
    projectAt facts (st k x y b s r a) (su k x y b s r a))
end
end R5TRCapSlice
