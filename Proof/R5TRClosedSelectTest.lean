import R5TRClosedSelect
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosedSelect
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRFibres R5TRNeighbors R5TRAssembly
open R5TRJoined (root rootAt rate closed chosen below_iff Bounds)
open R5TRClosed (record)
open R5TRPropagate (event Register)
open R5TRBooks (domainAt)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {q x y u p b : M.R} {s L D t : M.N} {A : M.R}
local notation "free₀" => free G (G.numeral G.zero)
local notation "row₀" => R5TRJoined.row a free₀
variable {v r : M.R} {B P : Axis M}

/-- Only the previous coordinate restricts the start of a cheaper tail. -/
def Test (G : Ground M) (P B : Axis M) (v : M.R) := ∀ i x,
    B.has x → P.lt x (G.col v i) → (∀ j, G.succ j = i → B.lt x (G.col v j)) → GoodAt G B x

omit [LinearOrder M.N] [Zero M.N] in
theorem tailAt (d : B.Defined) (h : Stream G B.has B.lt v) (i : M.N) :
    ∃ u, Stream G B.has B.lt u ∧ G.col u G.zero = G.col v i := by
  let p (i : M.N) := ∀ w, Stream G B.has B.lt w →
    ∃ u, Stream G B.has B.lt u ∧ G.col u G.zero = G.col w i
  have low : Simple (numCtx M) p := by
    refine allR ?_
    intro _ _ _ y _ t
    refine (streamLow G B d t).imp (exR ?_)
    intro _ _ _ w _ u
    exact (streamLow G B d u).and ((G.col_def (real u) (Local.Num.const _)).eq
      (G.col_def (real (w.real t)) (num ((y.trans w).num (numId M)))))
  refine G.induction low (fun z e => ⟨z,e,rfl⟩) ?_ i v h
  intro j ih u st
  obtain ⟨w,k⟩ := dropOne G u
  rw [←k]
  exact ih w ⟨fun m => by rw [k]; exact st.1 _,fun m => by rw [k,k]; exact st.2 _⟩

omit [LinearOrder M.N] [Zero M.N] in
/-- The test is local to one coordinate and allows the price tie-breaker. -/
theorem testIff (d : B.Defined) (h : Stream G B.has B.lt v) :
    Chosen G P B v ↔ Test G P B v := by
  constructor
  · intro pick i x mem cheap seam
    refine ⟨mem,?_⟩
    rintro ⟨z,l,rfl⟩
    obtain ⟨w,p,e,g⟩ := R5TRPropagate.insertStream G v z i
    refine pick.2 w ⟨?_,?_⟩ i ⟨p,by rw [e]; exact cheap⟩
    · intro j
      by_cases t : M.pred lessIndex j i
      · rw [p j t]; exact h.1 _
      obtain ⟨k,a',_⟩ := g _ t
      rw [a']; exact l.1 _
    intro j
    by_cases t : M.pred lessIndex j i
    · rw [p j t]
      by_cases a' : M.pred lessIndex (G.succ j) i
      · rw [p _ a']; exact h.2 _
      have same := G.ar.linear.trichotomous _ _ a' ((G.ar.succ j i).mpr t)
      rw [same,e]; exact seam _ same
    obtain ⟨k,u',v'⟩ := g _ t
    rw [u',v']; exact l.2 _
  intro test
  refine ⟨h,?_⟩
  rintro z st i ⟨pre,cheap⟩
  refine (test i _ (st.1 i) cheap ?_).2 (tailAt d st i)
  rintro j rfl
  rw [←pre j (G.ar.lt_succ _)]
  exact st.2 j

/-- All cheaper candidates already fail to start a tail inside the restricted row.
It remains to test exactly these candidates against the unrestricted free row. -/
theorem preservation (orig : Chosen G a.P (row₀) v) (seed : Chosen G a.P (initial a) r) :
    (∀ j, (initial a).has (G.col v j)) ↔ Test G a.P (row₀) r := by
  have stream : Stream G (row₀).has (row₀).lt r := by
    rw [←rowEq]
    exact ⟨fun i => (seed.1.1 i).1,seed.1.2⟩
  rw [←agree orig seed,←testIff (poolDefined a.w _ _ _) stream]
  exact ⟨fun e => e ▸ orig,fun t => (chooseBad G _ _ a.price.paid (poolDefined a.w a.H a.cmp free₀)
    (fun _ z => a.price.support _ z.1.1) ⟨v,orig.1⟩).unique orig t⟩

/-- The obstruction is a full bad tail where any restricted tail fails. -/
theorem gap (d : R5TRJoined.Actual a) (fam : a.FamilyAt q)
    (orig : Chosen G a.P (row₀) v) (seed : Chosen G a.P (initial a) r)
    (fail : ¬ Bounds a (rate f a.W) (closed f) q) :
    ∃ i x, (row₀).has x ∧ a.P.lt x (G.col r i) ∧
      (∀ j, G.succ j = i → (row₀).lt x (G.col r j)) ∧
      (∃ u, Stream G (row₀).has (row₀).lt u ∧ G.col u G.zero = x) ∧
      ¬ ∃ u, Stream G (initial a).has (initial a).lt u ∧ G.col u G.zero = x := by
  have no := mt (preservation orig seed).mpr (mt (complete d fam orig) fail)
  unfold Test at no
  obtain ⟨i,h⟩ := not_forall.mp no
  obtain ⟨x,hx⟩ := not_forall.mp h
  obtain ⟨mem,h₁⟩ := Classical.not_imp.mp hx
  obtain ⟨cheap,h₂⟩ := Classical.not_imp.mp h₁
  obtain ⟨seam,ng⟩ := Classical.not_imp.mp h₂
  refine ⟨i,x,mem,cheap,seam,of_not_not (fun h => ng ⟨mem,h⟩),?_⟩
  rintro ⟨u,st,rfl⟩
  rw [←rowEq] at seam
  exact ((testIff (initialLow a) seed.1).mp seed i _ (st.1 _) cheap seam).2 ⟨u,st,rfl⟩

/-- A single free-row test suffices for every original family at every grade. -/
theorem ofTest (f : Frame path R) (facts : Facts M) (w : HasW G) (sch : RealClock.Scheme G) :
    let a := Start.actual f facts w sch
    Test G a.P (R5TRJoined.row a free₀) (choice f facts w sch).choose →
    ∀ q, a.FamilyAt q → Bounds a (rate f a.W) (closed f) q := by
  intro a t q fam
  obtain ⟨v,orig,_⟩ := rowChosen f facts w sch
  exact complete (R5TRJoined.actual f facts w sch) fam orig
    ((preservation orig (choice f facts w sch).choose_spec.1).mpr t)
end
end R5TRClosedSelect
