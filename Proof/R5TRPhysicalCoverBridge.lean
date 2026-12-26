import R5TRPhysicalCoverReuse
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
open R5TRLastWord (Reads block onSource)
open R5TRPrice (Ancestor Legal)
variable {s r a i j k : M.N} {x y e g u v b : M.R}
local notation "D₀" => frozen W f facts
local notation "time" => event G (R.S k) false
local notation "pos₁" => R5TRBooks.pos f time
local notation "dist" => sub R (program pr_number R r) (program pr_number R a)
local notation "key" => Table.key (G:=G)

open R5TRSplit (raw owner)
variable {q tok : M.R}
local notation "X₀" => block f s r (col f x) (pos₁ x)
local notation "Y₀" => block f s a (col f y) (pos₁ y)
local notation "state" => f.p.stateAt s
local notation "N" => R.S (R.S k)
local notation "cap₀" => capped R state r N a

include facts in
theorem openingPhase (R : RawModel M.pred) (K a j i : M.N) :
    raw R (phase R K a j i) R.zero = R.S R.zero := by
  unfold phase
  exact (R5TRLastWord.measure R facts _ j _ R.zero).2.2.1

variable {L D n z : M.N} {A : M.R}
local notation "P" => phase R cap₀ a (pos₁ y)

theorem cover (c : Chart G (axis W) (Update f) F) (p : SenderPath f k q tok x b y)
    (dx : M.upper x (domain W F f)) (dy : M.upper y (domain W F f))
    (ex : G.col x G.zero = mother G s r e) (ey : G.col y G.zero = mother G s a g)
    (ux : Reads f D₀ (key x (pos₁ x)) u) (vy : Reads f D₀ (key y (pos₁ y)) v)
    (ly : Logged f y s L D A) (fit : Fits R X₀ Y₀ z)
    (st : Steps R cap₀ a (pos₁ y) dist (program pr_size R z) Y₀ n)
    (lt : Before R Y₀ (P n)) (old : Backed R L D a Y₀ (P n)) : R5TRPrice.Cover D₀ R dist u v := by
  obtain ⟨Z,read⟩ := series (f:=f) D₀ (G.col y G.zero) cap₀ a (pos₁ y)
  have hy := whole facts dy ey vy
  have start : ¬(D₀).Lt v (G.col Z G.zero) := by
    rw [Ground.zero,f.p.zero]; exact beginning (f:=f) hy (read _) st.1
  have last := ending facts c dy ly hy (read n) lt old
  have anc : Ancestor f x y := p.earlier
  refine anc.fitCover facts c dy ex ey (whole facts dx ex ux) hy (aligns facts fit) start last ?_ ?_
  · intro i _ j
    rw [read]; exact (D₀).letterMem ..
  intro i hi
  rw [Ground.succ,f.p.succ]
  refine ⟨(R5TRLastWord.opening facts ux).trans (R5TRLastWord.start f (read _)
    (openingPhase facts R _ _ _ _)).symm,fun _ l => R5TRLastWord.rawEq f hy (read _) ((st.2 _ hi).1 _ l),
    fun j => move (f:=f) facts (read _) (read _) ((st.2 _ hi).2 j)⟩

def Support (R : RawModel M.pred) (L D a V : M.N) :=
  ∀ i b, raw R V i = R.S (R.S b) → b < owner R a → ∃ m, m < L ∧ b = R.S (idNum R D m)

/-- The missing numerical projection of the literal cap. The position z
may depend on the physical route, not on the frozen names. -/
def ProjectAt (b : M.R) :=
  Scene W f facts k x y b s r a →
    ¬(bare f (x,pos₁ x) ∧ ¬bare f (y,pos₁ y)) →
    ∀ n Y, Above R state r N a n Y → (∃ z, Fits R X₀ Y₀ z) →
      ∃ L D A z, Logged f y s L D A ∧ Fits R X₀ Y₀ z ∧
        Steps R cap₀ a (pos₁ y) dist (program pr_size R z) Y₀ n ∧
        Slice R state Y Y₀ (P n) ∧ Support R L D a Y₀

def Project (W : Window G) (f : Frame path R) (facts : Facts M) :=
  ∀ k x y b s r a, ProjectAt (W:=W) (f:=f) (k:=k) (x:=x) (y:=y) (s:=s) (r:=r) (a:=a) facts b

theorem caps (c : Chart G (axis W) (Update f) F) (pr : Project W f facts) :
    R5TRPrice.Caps W F f facts q tok := by
  intro k x b y
  dsimp only
  intro p dx dy _ ty _ bare s a e r g ex ey u v ux vy
  have sc := scene facts c p dx dy ty ex ey
  have endPt : ∃ n Y, Above R (f.p.stateAt s) r (R.S (R.S k)) a n Y := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,out⟩ := sc
    exact out
  obtain ⟨n,Y,above⟩ := endPt
  obtain ⟨_,_,_,_,ly,fit,st,sl,old⟩ := pr k x y b s r a sc bare n Y above (sc.fit facts)
  have lt := cancel facts above.2 sl (((R5TRLastWord.measure R facts _ _ _ R.zero).2.2.1).trans
    (openingPhase facts R _ _ _ _).symm)
  refine cover facts c p dx dy ex ey ux vy ly fit st lt ?_
  intro t i j e g small early
  obtain ⟨m,u,h⟩ := old t i e (small.trans early)
  obtain ⟨r,origin⟩ := st.reuse (f:=f) facts early ⟨t,g⟩
  obtain ⟨n,v,w⟩ := old r j origin early
  exact ⟨m,n,u,v,h,w⟩
end
end R5TRPhysicalCover
