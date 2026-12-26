import R5TRNestRetain
import R5TRNestAccess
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
local notation "N" => R.S (R.S k)
variable {y d : M.R} {E : M.N} {B : M.R}

theorem atPrefix (c : Chart G (axis W) (Update f) F) (hy : M.upper y (domain W F f))
    (p : Prefix R G i D E A B) (e : G.col y G.zero = mother G s (R.M.atIndex D i) (data G i E B)) :
    Logged f y s i E B := by
  obtain ⟨_,_,_,_,l,g,u⟩ := logged c hy
  obtain ⟨rfl,_,eq⟩ := motherInj (g.symm.trans e)
  obtain ⟨rfl,rfl,rfl⟩ := dataInj eq
  exact ⟨l,by rw [e,p.1 _ le_rfl],u⟩

theorem arrivesLow (f : Frame path R) (s D k i : M.N) :
    Simple (numCtx M) (fun a => Arrives R (f.p.stateAt s) (R.S (R.S k))
      (R.M.atIndex D i) (R.M.atIndex D a)) := by
  have d := idxLow f (Local.Num.const D) (num (numId M))
  refine exN ?_
  intro _ _ _ p _ r
  have u := (Local.Num.const (R.pair (R.pair (f.p.stateAt s) (R.S (R.S k)))
    (R.M.atIndex D i))).pair G (num r)
  have z := (appLow (R:=R) (program_pr pr_walk) u).eq ((d.comp p).next G)
  unfold Ground.pack Ground.succ at z
  rw [f.p.pack,f.p.succ] at z
  exact z

include facts in
theorem followTag (c : Chart G (axis W) (Update f) F) (hx : M.upper x (domain W F f))
    (l : Logged f x s L D A) (hi : i < L) (hy : M.upper y (domain W F f))
    (p : Prefix R G i D E A B) (e : G.col y G.zero = mother G s (R.M.atIndex D i) (data G i E B))
    (g : Tag f y (pos f t y) d) (ne : d ≠ b) (aim : Aim f s D k b j i)
    (goal : b ≠ absent G → G.col A j = b)
    {a : M.N} (travel : Arrives R (f.p.stateAt s) N a (R.M.atIndex D i)) :
    ∃ h, h < i ∧ G.col A h = d ∧ Arrives R (f.p.stateAt s) N a (R.M.atIndex D h) ∧
      Aim f s D k b j h ∧ (names W).lt b d := by
  have z := atPrefix c hy p e
  have u := z.2.2
  rw [p.1 _ le_rfl] at u
  have cur := current_eq R facts u N
  rw [←finitePos f (R.S k) false y] at cur
  have dn : d ≠ absent G := by
    intro eq
    have bn := fun h => ne (eq.trans (Eq.symm h))
    obtain ⟨q,r,w⟩ := aim.resolve_left bn
    have a := (l.1.record facts).increasing facts _ _ q hi.le
    have nz := (peel R facts _ _ _ _ _ R.zero R.zero w a).1
    rcases g with h|⟨_,_,_,m'⟩
    · exact nz (cur.trans h.1)
    exact notAbsent W (refMem c ((domainAt W F f _).mp hy).2 m') eq
  obtain ⟨h,J,v,r,a⟩ := z.tag g dn
  have tag := (p.2 _ v).symm.trans r
  unfold idNum at a
  rw [p.1 _ v.le] at a
  have next := arriveNext facts travel (cur.trans a) (seesEarlier facts l.1 v hi.le)
  refine ⟨h,v,tag,next,?_⟩
  by_cases bn : b = absent G
  · refine ⟨.inl bn,.inl ⟨bn,.inl ?_⟩⟩
    obtain ⟨_,β,hβ,w⟩ := (domainAt W F f x).mp hx
    rw [l.2.1] at w
    rw [←tag]; exact (sorted c β hβ _ _ _ _ w h (v.trans hi)).1
  obtain ⟨q,r',w⟩ := aim.resolve_left bn
  have less := (l.1.record facts).increasing facts _ _ q hi.le
  obtain ⟨_,cmp,rest⟩ := (peel R facts _ _ _ _ _ _ _ w less).2 (cur.trans a)
    (seesEarlier facts l.1 v hi.le)
  have lt : j < h := by
    rcases lt_trichotomy j h with o|rfl|o
    · exact o
    · exact (ne (tag.symm.trans (goal bn))).elim
    exact (cmp ((l.1.record facts).increasing facts _ _ o (q.trans hi).le)).elim
  exact ⟨.inr ⟨lt,_,rest⟩,by rw [←tag,←goal bn]; exact (l.below c hx (v.trans hi) (q.trans hi)).mpr lt⟩
end
end R5TRNest
