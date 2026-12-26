import R5TRPhysicalCoverTransfer
import R5TRPriceOne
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
variable {s L D i j n a E : M.N} {A B x y b : M.R}
local notation "D₀" => frozen W f facts
local notation "adr" => R.M.atIndex D
local notation "id₀" => idNum R D

include facts in
theorem sameRef (l : Logged f x s L D A) (ly : Logged f y s a E B)
    (lt : a < L) (pre : Prefix R G a D E A B) (early : n < R.S (id₀ a)) :
    Ref f (G.col x G.zero) n b ↔ Ref f (G.col y G.zero) n b := by
  constructor
  · rintro ⟨_,_,_,_,u,e,_,h,eq,w⟩
    obtain ⟨rfl,_,t⟩ := motherInj (l.2.1.symm.trans e)
    obtain ⟨rfl,rfl,rfl⟩ := dataInj t
    have low : id₀ u < id₀ a := by rw [eq,R.s,R.M.lt_next_iff,R.M.next] at early; exact early
    have before : u < a := by
      rcases lt_trichotomy u a with z|rfl|z
      · exact z
      · exact (lt_irrefl _ low).elim
      exact (low.not_ge ((l.1.record facts).increasing facts _ _ z h.le).le).elim
    exact ⟨s,a,E,B,u,ly.2.1,ly.1,before,by rwa [pre.1 _ before.le],(pre.2 _ before).trans w⟩
  rintro ⟨_,_,_,_,u,e,_,h,eq,w⟩
  obtain ⟨rfl,_,t⟩ := motherInj (ly.2.1.symm.trans e)
  obtain ⟨rfl,rfl,rfl⟩ := dataInj t
  exact ⟨s,L,D,A,u,l.2.1,l.1,h.trans lt,by rwa [←pre.1 _ h.le],(pre.2 _ h).symm.trans w⟩

/-- Agreement also holds on unreferenced numbers, whose lookup falls back
on the same distinguished name. -/
theorem shared (W : Window G) (l : Logged f x s L D A) (ly : Logged f y s a E B)
    (lt : a < L) (pre : Prefix R G a D E A B) (early : n < R.S (id₀ a)) :
    G.col ((D₀).data (G.col x G.zero)) n = G.col ((D₀).data (G.col y G.zero)) n := by
  have look (p) : R5TRFibres.Query W f p n (G.col ((D₀).data p) n) :=
    ((binary_family G (allLow W f)).choose_spec p _).mp ((D₀).single p).choose_spec.1 n
  refine (querySingle W f facts _ _).unique ?_ (look (G.col y G.zero))
  have step (z) := sameRef (b:=z) facts l ly lt pre early
  unfold R5TRFibres.Query
  simp only [←step]
  exact look _

include facts in
/-- All logged addresses between sender and last parent are actual hosts
of the cut column. The containing slot survives the naked query. -/
theorem retained (c : Chart G (axis W) (Update f) F) (hx : M.upper x (domain W F f))
    (l : Logged f x s L D A) (lo : j < a) (hi : a < L) {C : M.N}
    (colAt : program pr_column R (R.pair (f.p.stateAt s) (adr a)) = R.S C) :
    ∃ h p H, limit R C ≤ h ∧ H ≠ R.zero ∧ f.At s (adr a) h p H ∧
      InHeight R (R.pair (adr a) h) (adr L) := by
  obtain ⟨_,β,hβ,g⟩ := (domainAt W F f _).mp hx
  rw [l.2.1] at g
  have before := (sorted c β hβ _ _ _ _ g a hi).2.2 _ lo
  obtain ⟨⟨u,v,co,first,res⟩,_,_,_,issued⟩ := l.1.2 a hi
  obtain ⟨_,_,_,_,_,h,_,p,J,_,_,src,inside⟩ := issued.resolve_left (by
    rintro ⟨t,e⟩; rw [e] at before; exact R5TRPrice.noFree W before)
  have dst := slot_of_column R facts co (program pr_skip R u)
  rw [←(firstLaw R facts u).2.2.2,first] at dst
  obtain ⟨e,w,z⟩ := f.returned facts src inside (l:=program pr_skip R u) (J:=v) dst res
  have lower := falls path facts s (addr R (adr a) h)
    (addr R (program pr_relative R (R.pair (R.pair (adr a) h)
      (adr (R.M.S a)))) (program pr_skip R u))
  dsimp only at lower
  rw [e,w,z] at lower
  have ne : J ≠ R.zero := by
    intro bad
    have zero : (readings path).level J = G.zero :=
      (R5TRRank.equations facts G J).1 (bad.trans f.p.zero.symm)
    rw [zero] at lower
    exact G.ar.zero _ (lower rfl)
  have ent := (slot_of_column R facts colAt _).symm.trans src
  exact ⟨h,p,J,le_of_not_gt (fun v => ne ((emptyIff R facts _ _ _ _ ent).1 v)),ne,src,
    (l.1.record facts).range facts ((R.M.next _ _).mpr hi) inside⟩
end
end R5TRPhysicalCover
