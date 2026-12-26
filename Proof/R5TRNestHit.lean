import R5TRNestTrace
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
variable {q tok : M.R} {k : M.N}
local notation "α" => stamp G (G.pair q tok)
local notation "t" => event G (R.S k) false
local notation "u" => event G k true
local notation "N" => R.S (R.S k)

def PathTo (f : Frame path R) (x : M.R) (s L D : M.N) (A : M.R) (i k : M.N) (b : M.R) :=
  (b = absent G ∧ R5TRPropagate.entry R (col f x) (R.S (R.S k)) = R.zero) ∨
  ∃ j J r, j < i ∧ G.col A j = b ∧
    f.At s (R.M.atIndex D L) (R.S (R.S k)) (R.S (idNum R D j)) J ∧
    sees R (R.M.atIndex D L) (R.M.atIndex D j) ∧
    runs R (f.p.stateAt s) (R.S (R.S k)) (R.M.atIndex D i) r = R.S (R.M.atIndex D j)

include facts in
theorem hitPath (c : Chart G (axis W) (Update f) F) (d : M.upper x (domain W F f))
    (l : Logged f x s L D A) (oldTag : Tag f x (pos f u x) α)
    (newTag : Tag f x (pos f t x) b) (lt : (names W).lt b α) :
    ∃ i, i < L ∧ G.col A i = α ∧ R.S k < limit R (col f x) ∧
      f.At s (R.M.atIndex D L) (R.S k) (R.S (idNum R D i)) R.zero ∧
      sees R (R.M.atIndex D L) (R.M.atIndex D i) ∧ PathTo f x s L D A i k b := by
  have neq : pos f t x ≠ pos f u x := by
    intro e
    rw [e] at newTag
    have z := R5TRBooks.unique facts (memHead W F f c d newTag) (memHead W F f c d oldTag)
    exact (namesPaid W).order.irrefl _ (.inr (stamped W _)) (z ▸ lt)
  simp only [finitePos] at neq oldTag newTag
  have m : R.S k < limit R (col f x) := by
    by_contra! g
    have e : R.S k < N := by rw [R.s]; exact R.M.lt_next _
    exact neq ((min_eq_right (g.trans e.le)).trans (min_eq_right g).symm)
  have w : N ≤ limit R (col f x) := by rw [congrFun R.s (R.S k)]; exact (R.M.next _ _).mpr m
  unfold index at oldTag newTag
  rw [min_eq_left m.le] at oldTag
  rw [min_eq_left w] at newTag
  obtain ⟨i,H,v,a,h⟩ := l.tag oldTag (notAbsent W (stamped W _))
  have z := (emptyIff R facts _ _ _ _ h).1 m
  subst H
  have oldSlot := (slot_of_column R facts l.2.2 _).trans h
  have p := seesEarlier facts l.1 v le_rfl
  refine ⟨i,v,a,m,oldSlot,p,?_⟩
  by_cases e : b = absent G
  · refine .inl ⟨e,?_⟩
    rcases newTag with z|⟨_,_,_,r⟩
    · exact z.1
    exact (notAbsent W (refMem c ((domainAt W F f _).mp d).2 r) e).elim
  obtain ⟨j,J,y,o,g⟩ := l.tag newTag e
  have h' := (slot_of_column R facts l.2.2 _).trans g
  have p' := seesEarlier facts l.1 y le_rfl
  obtain ⟨r,y'⟩ := route facts (f.p.valid s) l.2.2 m oldSlot h' p p'
  exact .inr ⟨j,J,r,(l.below c d v y).mp (by rwa [o,a]),o,h',p',y'⟩
end
end R5TRNest
