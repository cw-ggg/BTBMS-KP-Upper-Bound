import R5TROldColumnHost
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3200
namespace R5TROldColumn
open R5TRPhysicalCover R5TRNeighbors
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRNest
open scoped R5WCode
noncomputable section
variable {M : Model} {G : Ground M} {W : Window G} {F : M.F}
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {f : Frame path R} (facts : Facts M)
open R5TRLastWord (Reads block onSource)
open R5TRPrice (Ancestor Legal)
variable {s r a i j k : M.N} {x y e g u v b : M.R}
local notation "D₀" => frozen W f facts
local notation "time" => event G G.zero false
local notation "pos₁" => R5TRBooks.pos f time
local notation "dist" => sub R (program pr_number R r) (program pr_number R a)
local notation "key" => Table.key (G:=G)

open R5TRSplit (raw owner)
variable {q tok : M.R}
local notation "X₀" => block f s r (col f x) (pos₁ x)
local notation "Y₀" => block f s a (col f y) (pos₁ y)
local notation "state" => f.p.stateAt s
local notation "N" => R.S R.zero
local notation "cap₀" => capped R state r N a

variable {L D n z : M.N} {A : M.R}
local notation "P" => R5TRPhysicalCover.phase R cap₀ a (pos₁ y)


/-- Use the very same fitted prefix for the initial phase and all
subsequent phases, at the one-key query. -/
theorem strictAt (c : Chart G (axis W) (Update f) F) (p : OldPair f b x y)
    (dx : M.upper x (domain W F f)) (dy : M.upper y (domain W F f))
    (ex : G.col x G.zero = mother G s r e) (ey : G.col y G.zero = mother G s a g)
    (smaller : program pr_number R a < program pr_number R r)
    {Y : M.N} (above : Above R state r N a n Y)
    (steps : ∃ z, Fits R X₀ Y₀ z ∧ ∀ m, Steps R cap₀ a (pos₁ y) dist (program pr_size R z) Y₀ m)
    (slice : R5TRPhysicalCover.Slice R state Y Y₀ (P n)) :
    Less f (R5TRLastWord.C f W facts) time x y := by
  obtain ⟨_,_,_,ly,support⟩ := oldSupport facts c p dy ey
  obtain ⟨z,fit,all⟩ := steps
  have st := all n
  have strict := cancel facts above.2 slice (((R5TRLastWord.measure R facts _ _ _ R.zero).2.2.1).trans
    (openingPhase facts R _ _ _ _).symm)
  obtain ⟨_,ux⟩ := R5TRLastWord.readExists D₀ dx (pos₁ x)
  obtain ⟨_,vy⟩ := R5TRLastWord.readExists D₀ dy (pos₁ y)
  apply (R5TRLastWord.onDomain facts c dx dy time).mpr
  apply (R5TRLastWord.onReads facts ux vy).mpr
  refine (firstCover facts c p smaller dx dy ex ey ux vy ly fit st strict ?_).strict facts f
    (R5TRLastWord.mem ux) (R5TRLastWord.mem vy)
  intro t i j h k small early
  obtain ⟨m,l₁,first⟩ := support t i h (small.trans early)
  obtain ⟨r,old⟩ := st.reuse (f:=f) facts early ⟨t,k⟩
  obtain ⟨j,l₂,second⟩ := support r j old early
  exact ⟨m,j,l₁,l₂,first,second⟩
end
end R5TROldColumn
