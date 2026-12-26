import R5TRCapSupportModel
import R5TRPhysicalCoverBridge
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3200
namespace R5TRCapSupport
open R5TRPhysicalCover
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRNest
open scoped R5WCode
noncomputable section
variable {M : Model} {G : Ground M} {W : Window G} {F : M.F}
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {f : Frame path R} (facts : Facts M)
open R5TRLastWord (block)
variable {s r a k : M.N} {x y b : M.R}
local notation "D₀" => frozen W f facts
local notation "time" => event G (R.S k) false
local notation "pos₁" => R5TRBooks.pos f time
local notation "dist" => sub R (program pr_number R r) (program pr_number R a)

open R5TRSplit (raw owner)
local notation "X₀" => block f s r (col f x) (pos₁ x)
local notation "Y₀" => block f s a (col f y) (pos₁ y)
local notation "state" => f.p.stateAt s
local notation "N" => R.S (R.S k)
local notation "cap₀" => capped R state r N a

include facts in
theorem skipped (y : M.R) : program pr_skip R (col f y) ≤ pos₁ y := by
  rw [finitePos,←R5TRPropagate.starts R facts]
  unfold index
  apply min_le_min_right
  rw [R.s,R.z,R.M.next]
  exact (R.M.zero _).trans_lt (R.M.lt_next _)

/-- Keep both original headers and the common address and name prefix. -/
theorem loggedSupport (sc : Scene W f facts k x y b s r a) :
    ∃ L D A I E B, Logged f x s L D A ∧ Logged f y s I E B ∧ Prefix R G I D E A B ∧
      r = R.M.atIndex D L ∧ a = R.M.atIndex E I ∧ R.zero < I ∧ I < L ∧ Support R I E a Y₀ := by
  obtain ⟨L,D,A,i,I,E,B,j,_,_,lx,ly,pre,rx,ay,low,le,hi,_⟩ := sc
  have eq := ay.trans (pre.1 _ le_rfl).symm
  have pos : R.zero < I := by rw [R.z]; exact (R.M.zero _).trans_lt low
  refine ⟨L,D,A,I,E,B,lx,ly,pre,rx,eq,pos,le.trans_lt hi,?_⟩
  rw [eq]
  intro t n read old
  obtain ⟨h,u,z,_⟩ := blockIndex facts ly.1 pos ly.2.2 (skipped (k:=k) facts y) read old
  exact ⟨h,u,z⟩

variable {n t : M.N}

theorem positive (R : RawModel M.pred) (n : M.N) : R.zero < R.S n := by
  rw [R.z,R.s]; exact (R.M.zero _).trans_lt (R.M.lt_next _)

theorem noZero (sc : Scene W f facts k x y b s r a) (t : M.N) :
    raw R Y₀ t ≠ R.S (R.S R.zero) := by
  intro h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,u⟩ := loggedSupport facts sc
  obtain ⟨_,_,eq⟩ := u t R.zero h (positive R _)
  exact (positive R _).ne eq

/-- The lookup succeeds on both original records. This excludes the fallback
branch even when the recorded name happens to equal the fallback value. -/
theorem actualRead (c : Chart G (axis W) (Update f) F) (dy : M.upper y (domain W F f))
    (sc : Scene W f facts k x y b s r a) (read : raw R Y₀ t = R.S (R.S n))
    (old : n < owner R a) :
    t < program pr_length R Y₀ ∧ R.zero < n ∧
    ∃ p, Ref f (G.col x G.zero) n p ∧ Ref f (G.col y G.zero) n p ∧ (axis W).has p ∧
      p ≠ absent G ∧ G.col ((D₀).data (G.col x G.zero)) n = p ∧
        G.col ((D₀).data (G.col y G.zero)) n = p := by
  obtain ⟨_,_,_,_,_,B,lx,ly,pre,_,_,_,hi,u⟩ := loggedSupport facts sc
  obtain ⟨i,lt,eq⟩ := u t n read old
  have len : t < program pr_length R Y₀ := by
    by_contra e
    exact (positive R _).ne' (read.symm.trans (padding R facts (by rw [R.less]; exact e)))
  have ry : Ref f (G.col y G.zero) n (G.col B i) := ⟨_,_,_,_,i,ly.2.1,ly.1,lt,eq,rfl⟩
  have rx : Ref f (G.col x G.zero) n (G.col B i) := by
    refine ⟨_,_,_,_,i,lx.2.1,lx.1,lt.trans hi,?_,(pre.2 _ lt).symm⟩
    unfold idNum at eq
    rwa [pre.1 _ lt.le] at eq
  have w := ((domainAt W F f _).mp dy).2
  have mem := refMem c w ry
  refine ⟨len,by rw [eq]; exact positive R _,_,rx,ry,mem,notAbsent W mem,?_,
    R5TRLastWord.query facts c w ry⟩
  exact (querySingle W f facts _ _).unique
    (((binary_family G (allLow W f)).choose_spec _ _).mp ((D₀).single _).choose_spec.1 n) (.inl ⟨rx,mem⟩)

local notation "P" => R5TRPhysicalCover.phase R cap₀ a (pos₁ y)

theorem projectAt_iff :
    ProjectAt (W:=W) (f:=f) (k:=k) (x:=x) (y:=y) (s:=s) (r:=r) (a:=a) facts b ↔
    (Scene W f facts k x y b s r a →
      ¬(bare f (x,pos₁ x) ∧ ¬bare f (y,pos₁ y)) →
      ∀ n Y, Above R state r N a n Y → (∃ z, Fits R X₀ Y₀ z) →
        ∃ z, Fits R X₀ Y₀ z ∧ Steps R cap₀ a (pos₁ y) dist (program pr_size R z) Y₀ n ∧
          R5TRPhysicalCover.Slice R state Y Y₀ (P n)) := by
  constructor
  · intro h sc test n Y up fit
    obtain ⟨_,_,_,z,_,u,v,w,_⟩ := h sc test n Y up fit
    exact ⟨z,u,v,w⟩
  intro h sc test n Y up fit
  obtain ⟨z,u,v,w⟩ := h sc test n Y up fit
  obtain ⟨_,_,_,_,_,_,_,ly,_,_,_,_,_,old⟩ := loggedSupport facts sc
  exact ⟨_,_,_,z,ly,u,v,w,old⟩
end
end R5TRCapSupport
