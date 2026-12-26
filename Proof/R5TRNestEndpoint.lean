import R5TRNestSender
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
variable {y : M.R}

/-- The physical start of the path belongs to a specific offer on `q`.
The selected representative uses the entire mother code of that offer. -/
theorem SenderPath.fromRequest (p : SenderPath f k q tok x b y) (sel : Family W H t q) :
    ∃ r z s L D A i E B, Logged f x s L D A ∧ i < L ∧ G.col A i = α ∧
      Prefix R G i D E A B ∧ Register.mom G q r = mother G s (R.M.atIndex D i) (data G i E B) ∧
      G.col z G.zero = Register.mom G q r ∧ InUnion W H t z ∧ EarlierAlias f x z ∧
      PathTo f x s L D A i k b ∧ ReachedPrefix f s D k i A y := by
  obtain ⟨s,L,D,A,i,l,h,sig,_,_,_,target,travel⟩ := p
  obtain ⟨_,E,B,pre,g⟩ := l.1.2 i h
  rw [sig] at g
  obtain ⟨_,_,r,_,_,_,_,eq,v,_⟩ := sentOfStamp f g
  obtain ⟨rfl,rfl⟩ := G.pair_eq eq
  have mom : Register.mom G q r = mother G s (R.M.atIndex D i) (data G i E B) := by
    rw [Register.mom,v,name,(Rows.fields _ _ _).2]
  obtain ⟨z,w,a⟩ := sel r
  exact ⟨r,z,s,L,D,A,i,E,B,l,h,sig,pre,mom,w,a,
    ⟨s,L,D,A,i,E,B,l.2.1,l.1,h,pre,w.trans mom⟩,target,travel⟩

local notation "N" => R.S (R.S k)

include facts in
/-- With a present target, the selected sender is precisely one jump before
it on the same walk. With no target, the walk ends at an exhausted sender. -/
theorem SenderPath.endpoint (p : SenderPath f k q tok x b y)
    (c : Chart G (axis W) (Update f) F) (hx : M.upper x (domain W F f))
    (hy : M.upper y (domain W F f)) (g : Tag f y (pos f t y) b) :
    ∃ s L D A i a E B, Logged f x s L D A ∧ i < L ∧ G.col A i = α ∧
      a ≤ i ∧ Prefix R G a D E A B ∧ G.col y G.zero = mother G s (R.M.atIndex D a) (data G a E B) ∧
      Arrives R (f.p.stateAt s) N (R.M.atIndex D i) (R.M.atIndex D a) ∧
      ((b = absent G ∧ R5TRPropagate.entry R (col f x) N = R.zero ∧
        current R (f.p.stateAt s) N (R.M.atIndex D a) = R.zero) ∨
       ∃ j J, j < a ∧ G.col A j = b ∧ f.At s (R.M.atIndex D L) N (R.S (idNum R D j)) J ∧
        runs R (f.p.stateAt s) N (R.M.atIndex D a) (R.S R.zero) = R.S (R.M.atIndex D j)) := by
  obtain ⟨s,L,D,A,i,l,hi,sig,_,_,_,target,a,E,B,le,pre,e,travel⟩ := p
  refine ⟨s,L,D,A,i,a,E,B,l,hi,sig,le,pre,e,travel,?_⟩
  have z := atPrefix c hy pre e
  have src := z.2.2
  rw [pre.1 _ le_rfl] at src
  have cur := current_eq R facts src N
  rw [←finitePos f (R.S k) false y] at cur
  rcases target with ⟨abs,missing⟩|⟨j,J,_,lt,eq,w,_⟩
  · rcases g with h|⟨_,_,_,r⟩
    · exact .inl ⟨abs,missing,cur.trans h.1⟩
    exact (notAbsent W (refMem c ((domainAt W F f _).mp hy).2 r) abs).elim
  obtain ⟨_,β,hβ,wr⟩ := (domainAt W F f x).mp hx
  rw [l.2.1] at wr
  have mem := (sorted c β hβ _ _ _ _ wr j (lt.trans hi)).1
  have bn : b ≠ absent G := eq ▸ notAbsent W mem
  obtain ⟨j',K,v,r,u'⟩ := z.tag g bn
  have same := (pre.2 _ v).symm.trans r
  have jj : j' = j := by
    have no : ¬(names W).lt b b := (namesPaid W).order.irrefl _ (.inr (eq ▸ mem))
    rcases lt_trichotomy j' j with o|o|o
    · exact (no (by simpa only [eq,same] using
        (l.below c hx (lt.trans hi) ((v.trans_le le).trans hi)).mpr o)).elim
    · exact o
    exact (no (by simpa only [eq,same] using
      (l.below c hx ((v.trans_le le).trans hi) (lt.trans hi)).mpr o)).elim
  subst j'
  unfold idNum at u'
  rw [pre.1 _ v.le] at u'
  exact .inr ⟨j,J,v,eq,w,(extend facts R _ _ _ _ _ _ _).2
    (extend facts R _ _ _ a a a a).1 (cur.trans u') (seesEarlier facts l.1 v (le.trans hi.le))⟩
end
end R5TRNest
