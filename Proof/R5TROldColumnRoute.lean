import R5TROldColumnRead
import R5TRPhysicalCoverBridge
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TROldColumn
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRFibres R5TRNeighbors
open R5TRPropagate (Window event Register)
open R5TRBooks (Picked InUnion Rule cells names namesPaid read domainAt memHead writtenTag)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {W : Window G} {F C S : M.F} {P : Axis M} {x y A tag : M.R} {s L U i : M.N}
local notation "start₀" => event G G.zero false
open R5TRNest (Arrives arrivesSelf arriveNext runs current_eq pr_walk)
open R5TRPhysicalCover (Above modelCover)
open R5TRPropagate (limit starts emptyIff)
open R5TRSplit
open scoped R5WCode
variable (facts : Facts M) {r j H k : M.N} {γ : M.R}
local notation "one" => R.S R.zero
local notation "adr" => R.M.atIndex U
local notation "state" => f.p.stateAt s
include facts

/-- All intermediate links point back along the same genuine one-key
walk, even if the length of the log is nonstandard. -/
 
theorem walkLog (log : Log f s L U A) (le : i ≤ L) : Arrives R state one (adr L) (adr i) := by
  let P (a) := i ≤ a ∧ Arrives R state one (adr L) (adr a)
  have low : Simple (numCtx M) P := by
    have h := ((num (numId M)).lt (Local.Num.const i)).neg
    rw [R.less] at h
    simp only [not_lt] at h
    refine h.and (exN ?_)
    intro _ _ _ p _ n
    have d := idxLow f (Local.Num.const U) (num (numId M))
    have u := (Local.Num.const (R.pair (R.pair state one) (adr L))).pair G (num n)
    have z := (appLow (R:=R) (program_pr pr_walk) u).eq ((d.comp p).next G)
    unfold Ground.pack Ground.succ at z
    rw [f.p.pack,f.p.succ] at z
    exact z
  obtain ⟨a,⟨b,path'⟩,min'⟩ := leastNumber G low ⟨L,le,arrivesSelf facts _ _ _ _⟩
  have hi : a ≤ L := le_of_not_gt fun u => min' L (by rwa [R.less]) ⟨le,arrivesSelf facts _ _ _ _⟩
  rcases b.eq_or_lt with rfl|b
  · exact path'
  rcases R5TRTrack.view R a with e|⟨t,e⟩
  · rw [e,R.z] at b; exact (not_lt.mpr (R.M.zero i) b).elim
  rw [e,congrFun R.s t] at hi b path' min'
  obtain ⟨c,J,col,first,seen⟩ := (log.2 t ((R.M.next _ _).mp hi)).1
  have now := current_eq R facts col one
  rw [starts R facts,R5TRPropagate.entry,←(firstLaw R facts _).2.2.2,first] at now
  exact (min' t (by rw [R.less]; exact R.M.lt_next _) ⟨R.M.lt_next_iff.mp b,
    arriveNext facts path' now seen⟩).elim

/-- The cap is at exactly the first cut. It reaches the upper endpoint
through the mother's unshortened log. -/
theorem oldAbove (pair : OldPair f γ x y) :
    ∃ s t a e g n Y, G.col x G.zero = mother G s t e ∧ G.col y G.zero = mother G s a g ∧
      program pr_number R a < program pr_number R t ∧
      Above R (f.p.stateAt s) t (R.S R.zero) a n Y := by
  obtain ⟨s,L,U,A,j,k,H,i,r,J,E,B,D,V,log,src,lt,l,_,slot,st,_,_,_,_,ex,ey⟩ := pair
  obtain ⟨_,col,h,old,seen,_⟩ := rootAt facts src lt
  obtain ⟨_,_,c,cut,_⟩ := st
  obtain rfl := R.succ_injective (c.symm.trans col)
  have diff := (log.record facts).increasing facts _ _ l le_rfl
  have empty : top R (body R (R.M.atIndex U L) H i) = R.zero := by
    by_contra neq
    rw [(firstLaw R facts _).2.2.2,(h.2.1 neq).1,show program pr_rAt R _ = _ from h.1] at cut
    have same := congrArg R.left (R.succ_injective cut)
    rw [R.left_pair,R.left_pair] at same
    exact diff.ne (R.succ_injective same.symm)
  rw [empty] at old
  have pos : R.zero < limit R (body R (R.M.atIndex U L) H i) := by
    refine lt_of_le_of_ne (by rw [R.z]; exact R.M.zero _) ?_
    exact fun t => (emptyIff R facts _ _ _ _ h.1).2 t empty
  have le := (R.M.next _ _).mpr l
  have low := (log.record facts).increasing facts _ _ (R.M.lt_next r) le
  obtain ⟨n,Y,above⟩ := modelCover facts (f.p.valid _) col pos old slot low seen (walkLog facts log le)
  refine ⟨_,_,_,_,_,n,Y,ex,ey,?_,above⟩
  have step := (preserve R facts R.zero _ _ _ seen).2.1
  rcases le.eq_or_lt with eq|lt
  · rw [eq]; exact step
  exact ((log.record facts).increasing facts _ _ lt le_rfl).trans step
end
end R5TROldColumn
