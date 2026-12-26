import R5TROldColumnFit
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

-- Reuse the numerical bridge for a single consumed slot and sibling logs.
theorem firstCover (c : Chart G (axis W) (Update f) F) (p : OldPair f b x y)
    (smaller : program pr_number R a < program pr_number R r)
    (dx : M.upper x (domain W F f)) (dy : M.upper y (domain W F f))
    (ex : G.col x G.zero = mother G s r e) (ey : G.col y G.zero = mother G s a g)
    (ux : Reads f D₀ (key x (pos₁ x)) u) (vy : Reads f D₀ (key y (pos₁ y)) v)
    (ly : Logged f y s L D A) (fit : Fits R X₀ Y₀ z)
    (st : Steps R cap₀ a (pos₁ y) dist (program pr_size R z) Y₀ n)
    (lt : Before R Y₀ (P n)) (old : Backed R L D a Y₀ (P n)) : R5TRPrice.Cover D₀ R dist u v := by
  obtain ⟨Z,read⟩ := series (f:=f) D₀ (G.col y G.zero) cap₀ a (pos₁ y)
  have hy := R5TRPhysicalCover.whole facts dy ey vy
  have start : ¬(D₀).Lt v (G.col Z G.zero) := by
    rw [Ground.zero,f.p.zero]; exact beginning (f:=f) hy (read _) st.1
  have last := ending facts c dy ly hy (read n) lt old
  obtain ⟨w,hw,left,right⟩ := R5TRPrice.insertExists (f:=f) facts (R5TRLastWord.mem ux)
    (R5TRLastWord.mem vy) (dist) (program pr_size R z)
  have upper := pairBound facts smaller (pairedLookup facts c p dx) (R5TRPhysicalCover.whole facts dx ex ux) hy
    (aligns facts fit) left right
  refine ⟨program pr_size R z,w,Z,n,hw,upper,start,last,?_,?_⟩
  · intro i _ j
    rw [read]; exact (D₀).letterMem ..
  intro i hi
  rw [Ground.succ,f.p.succ]
  refine ⟨(R5TRLastWord.opening facts ux).trans (R5TRLastWord.start f (read _)
    (openingPhase facts R _ _ _ _)).symm,fun j l => (left j l).trans (R5TRLastWord.rawEq f hy (read _) ((st.2 _ hi).1 _ l)),
    fun j => ⟨right j,move (f:=f) facts (read _) (read _) ((st.2 _ hi).2 j)⟩⟩

/-- A one-key projection, separate from the later two-or-more-key `Scene`.
The existence of the actual strict cap is a theorem (`oldAbove`). -/
def FirstProjectAt (b : M.R) :=
  OldPair f b x y → M.upper x (domain W F f) → M.upper y (domain W F f) →
  ¬(bare f (x,pos₁ x) ∧ ¬bare f (y,pos₁ y)) →
  ∀ e g, G.col x G.zero = mother G s r e → G.col y G.zero = mother G s a g →
    ∀ n Y, Above R state r N a n Y →
      ∃ L D A z, Logged f y s L D A ∧ Fits R X₀ Y₀ z ∧
        Steps R cap₀ a (pos₁ y) dist (program pr_size R z) Y₀ n ∧
        R5TRPhysicalCover.Slice R state Y Y₀ (P n) ∧ Support R L D a Y₀

def FirstProject (W : Window G) (F : M.F) (f : Frame path R) :=
  ∀ b x y s r a, FirstProjectAt (W:=W) (F:=F) (f:=f) (x:=x) (y:=y) (s:=s) (r:=r) (a:=a) b

theorem oldCovers (c : Chart G (axis W) (Update f) F) (p : FirstProject W F f) :
    OldCovers W F f facts := by
  intro b x y pair dx dy bare u v ux vy
  obtain ⟨s,r,a,e,g,n,Y,ex,ey,lt,above⟩ := oldAbove facts pair
  obtain ⟨_,_,_,_,ly,fit,st,sl,support⟩ := p b x y s r a pair dx dy bare e g ex ey n Y above
  have strict := cancel facts above.2 sl (((R5TRLastWord.measure R facts _ _ _ R.zero).2.2.1).trans
    (openingPhase facts R _ _ _ _).symm)
  refine .inl ⟨_,firstCover facts c pair lt dx dy ex ey ux vy ly fit st strict ?_⟩
  intro t i j h k small early
  obtain ⟨m,l₁,first⟩ := support t i h (small.trans early)
  obtain ⟨r,old⟩ := st.reuse (f:=f) facts early ⟨t,k⟩
  obtain ⟨j,l₂,second⟩ := support r j old early
  exact ⟨m,j,l₁,l₂,first,second⟩
end
end R5TROldColumn
