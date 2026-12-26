import R5TRNestRoute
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
open GapStudy.ThreeSort.Arithmetic

include facts in
theorem seesEarlier (l : Log f s L D A) (hi : i < j) (hj : j ≤ L) :
    sees R (R.M.atIndex D j) (R.M.atIndex D i) := by
  let a := R.M.atIndex D i
  let P (k : M.N) := i < k → k ≤ L → sees R (R.M.atIndex D k) a
  have ad : Geo.Ad R.M P := by
    have t := (internal R (program_pr pr_resolve)).comp
      (((R.M.K D).idx R.M.idFn).pair (R.M.K (program pr_number R a)))
    apply ((R.M.K i).lt R.M.idFn).imp
    apply (R.M.idFn.le (R.M.K L)).imp
    apply (t.eq (R.M.K (R.S a))).of_eq
    intro k
    rw [←R.p]; rfl
  refine R.M.ind ad (fun h => (not_lt.mpr (R.M.zero i) h).elim) ?_ j hi hj
  intro k ih u v
  have lt := (R.M.next _ _).mp v
  obtain ⟨_,_,_,_,e⟩ := (l.2 k lt).1
  rcases R.M.cleave u with t|t
  · have g := (l.record facts).increasing facts _ _ t lt.le
    exact (collapse R facts _ _ _ _ e g).symm.trans (ih t lt.le)
  subst k; exact e

def Logged (f : Frame path R) (x : M.R) (s L D : M.N) (A : M.R) :=
  Log f s L D A ∧ G.col x G.zero = mother G s (R.M.atIndex D L) (data G L D A) ∧
  program pr_column R (R.pair (f.p.stateAt s) (R.M.atIndex D L)) = R.S (col f x)

theorem logged (c : Chart G (axis W) (Update f) F) (d : M.upper x (domain W F f)) :
    ∃ s L D A, Logged f x s L D A := by
  obtain ⟨s,L,D,A,l,e,g⟩ := record c d
  exact ⟨s,L,D,A,l,by rw [e,aliasMother],g⟩

abbrev idNum (R : RawModel M.pred) (D i : M.N) := program pr_number R (R.M.atIndex D i)

theorem Logged.tag (l : Logged f x s L D A) (h : Tag f x n b) (u : b ≠ absent G) :
    ∃ i H, i < L ∧ G.col A i = b ∧
      R5TRPropagate.entry R (col f x) n = R.S (R.pair (R.S (idNum R D i)) H) := by
  rcases h with ⟨_,e⟩|⟨_,H,g,_,_,_,_,i,e,_,v,t,a⟩
  · exact (u e).elim
  obtain ⟨rfl,_,p⟩ := motherInj (l.2.1.symm.trans e)
  obtain ⟨rfl,rfl,rfl⟩ := dataInj p
  exact ⟨_,_,v,a,by rwa [t] at g⟩

theorem Logged.below (l : Logged f x s L D A) (c : Chart G (axis W) (Update f) F)
    (d : M.upper x (domain W F f)) (hi : i < L) (hj : j < L) :
    (names W).lt (G.col A j) (G.col A i) ↔ j < i := by
  obtain ⟨_,β,m,w⟩ := (domainAt W F f x).mp d
  rw [l.2.1] at w
  have y := sorted c β m _ _ _ _ w
  have a : (names W).has (G.col A i) := .inr (y i hi).1
  have b' : (names W).has (G.col A j) := .inr (y j hj).1
  refine ⟨fun h => ?_,fun h => .inr ⟨(y j hj).1,(y i hi).1,(y i hi).2.2 _ h⟩⟩
  rcases lt_trichotomy j i with e|rfl|e
  · exact e
  · exact ((namesPaid W).order.irrefl _ a h).elim
  have rev : (names W).lt (G.col A i) (G.col A j) :=
    .inr ⟨(y i hi).1,(y j hj).1,(y j hj).2.2 _ e⟩
  exact ((namesPaid W).order.irrefl _ a ((namesPaid W).order.trans _ _ _ a b' a rev h)).elim
end
end R5TRNest
