import R5TRNestEndpoint
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000
namespace R5TRNest
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRBooks
noncomputable section
open R5TRPropagate R5WCode R5TRFibres
variable {M : Model} {G : Ground M} {W : Window G} {F : M.F}
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {f : Frame path R} (facts : Facts M)
variable {s L D i j n : M.N} {A x b : M.R}
variable {k : M.N} {H C : M.F} {P : Axis M}
local notation "t" => event G (R.S k) false
variable {q tok : M.R}
local notation "α" => stamp G (G.pair q tok)
local notation "u" => event G k true
variable {v z : M.R}

/-- The coordinate is arbitrary among all hits on the old stream. -/
theorem selectedPath (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C P) H)
    (r : Presentation ((frozen W f facts).rows f 0 (mothers W H)) q)
    (oldChoice : Chosen G P (Row W F f C H u α) z)
    (lt : (names W).lt b α) (newChoice : Chosen G P (Row W F f C H t b) v)
    (hit : Tag f (G.col z i) (pos f t (G.col z i)) b) :
    ∃ y, InUnion W H t y ∧ Tag f y (pos f t y) b ∧ SenderPath f k q tok (G.col z i) b y :=
  senderPath facts c h (oldChoice.1.1 i).1.1 (oldChoice.1.1 i).2 hit lt
    (selectedFamily h r _ (here G _ _)) ⟨v,newChoice.1⟩

/-- Inputs match the lower-fibre branch of `R5TRBooks.One`. -/
theorem minimumPath (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C P) H)
    (r : Presentation ((frozen W f facts).rows f 0 (mothers W H)) q)
    (oldChoice : Chosen G P (Row W F f C H u α) z) (small : Smallest W f t z b)
    (lt : (names W).lt b α) (newChoice : Chosen G P (Row W F f C H t b) v) :
    ∃ i y, Tag f (G.col z i) (pos f t (G.col z i)) b ∧
      InUnion W H t y ∧ Tag f y (pos f t y) b ∧ SenderPath f k q tok (G.col z i) b y := by
  obtain ⟨i,hit⟩ := small.1
  exact ⟨i,_,hit,(selectedPath facts c h r oldChoice lt newChoice hit).choose_spec⟩

theorem selectedHit (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C P) H)
    (r : Presentation ((frozen W f facts).rows f 0 (mothers W H)) q)
    (oldChoice : Chosen G P (Row W F f C H u α) z)
    (lt : (names W).lt b α) (newChoice : Chosen G P (Row W F f C H t b) v)
    (hit : Tag f (G.col z i) (pos f t (G.col z i)) b) :
    ∃ y, InUnion W H t y ∧ Tag f y (pos f t y) b ∧ EarlierAlias f (G.col z i) y := by
  obtain ⟨y,u',g,p⟩ := selectedPath facts c h r oldChoice lt newChoice hit
  exact ⟨y,u',g,p.earlier⟩

theorem minimumHit (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C P) H)
    (r : Presentation ((frozen W f facts).rows f 0 (mothers W H)) q)
    (oldChoice : Chosen G P (Row W F f C H u α) z) (small : Smallest W f t z b)
    (lt : (names W).lt b α) (newChoice : Chosen G P (Row W F f C H t b) v) :
    ∃ i y, Tag f (G.col z i) (pos f t (G.col z i)) b ∧
      InUnion W H t y ∧ Tag f y (pos f t y) b ∧ EarlierAlias f (G.col z i) y := by
  obtain ⟨i,y,w,u',g,p⟩ := minimumPath facts c h r oldChoice small lt newChoice
  exact ⟨i,y,w,u',g,p.earlier⟩
end
end R5TRNest
