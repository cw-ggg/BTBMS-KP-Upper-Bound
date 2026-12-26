import R5TRNestLog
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
variable {C L H : M.F} {P : Axis M} {x b : M.R}

theorem record (c : Chart G (axis W) (Update f) F) (d : M.upper x (domain W F f)) :
    ∃ s l D A, Log f s l D A ∧ x = name G s (R.M.atIndex D l) (limit R (col f x)) (data G l D A) ∧
    program pr_column R (R.pair (f.p.stateAt s) (R.M.atIndex D l)) = R.S (col f x) := by
  obtain ⟨a,β,y,w⟩ := (domainAt W F f _).mp d
  obtain ⟨s,t,e,g,r⟩ := source f a
  obtain ⟨_,l,D,A,u,z⟩ := chartRegistered c y w
  rw [g,aliasMother] at z
  obtain ⟨rfl,rfl,rfl⟩ := motherInj z
  exact ⟨_,_,_,_,u,g,r⟩

include facts in
theorem later (c : Chart G (axis W) (Update f) F) (d : M.upper x (domain W F f))
    {j k J : M.N} (v : R5TRPropagate.entry R (col f x) (R.S j) = R.S (R.pair k J)) :
    ∃ b, Ref f (G.col x G.zero) k b := by
  obtain ⟨s,l,D,A,u,g,r⟩ := record c d
  obtain ⟨i,t,e,_⟩ := locate facts u ((slot_of_column R facts r _).trans v)
  exact ⟨_,s,l,D,A,i,(congrArg (fun y => G.col y G.zero) g).trans (aliasMother G _ _ _ _),u,t,e,rfl⟩

/- The only selection fact used for nesting is that a chosen occurrence
belongs to the domain. No requirement that a written mother was chosen. -/
include facts in
theorem nest (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C P) H) : Nest W H f := by
  intro x n p q J chosen i _ hit _
  exact later facts c (selectedBefore h (here G n true) ((selectedAt W H _ _).mpr chosen)).1 hit

include facts in
theorem total (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C P) H) {s : M.R} (hs : (old G).has s)
    (v : BeforeCut W F f H s x) : ∃! b, (names W).has b ∧ Tag f x (pos f s x) b := by
  obtain ⟨b,hb,u⟩ := R5TRBooks.total facts c h (nest facts c h) hs v
  exact ⟨_,⟨hb,u⟩,fun _ g => R5TRBooks.unique facts (a:=(x,pos f s x)) ⟨g.2,g.1⟩ ⟨u,hb⟩⟩
end
end R5TRNest
