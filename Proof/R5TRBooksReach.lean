import R5TRBooksLetters
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRBooks
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback
noncomputable section
open R5TRPropagate R5WCode R5TRFibres
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {G : Ground M} (W : Window G) (F : M.F)
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} (f : Frame path R) (facts : Facts M) {X : Type} {Γ : Ctx M X}
variable {W F f} {C H : M.F} {P : Axis M} {s x b : M.R}

theorem chosenTag (c : Chart G (cells W) (Rule W F f C P) H)
    (hs : (old G).has s) (h : InUnion W H s x) : ∃ d, Tag f x (pos f s x) d := by
  obtain ⟨d,v,u⟩ := h
  obtain ⟨_,q,a,i,rfl⟩ := (read c hs v _).mp u
  exact ⟨_,(a.1.1 i).2⟩

/-- Only a strict physical drop after a chosen naked head still needs
path nesting. The lookup must be inside this very same immutable log. -/
def Nest (W : Window G) (H : M.F) (f : Frame path R) := ∀ x n p q J,
    InUnion W H (event G n true) x →
    let i := pos f (event G n true) x
    R5TRPropagate.entry R (col f x) i = R.S (R.pair p R.zero) →
    R5TRPropagate.entry R (col f x) (R.S i) = R.S (R.pair q J) → q < p →
    ∃ b, Ref f (G.col x G.zero) q b

include facts in
theorem writtenTag (c : Chart G (axis W) (Update f) F) (d : Static f x)
    {β : M.R} (k : (axis W).has β) (w : G.edge F β (G.col x G.zero)) :
    Tag f x (pos f (event G G.zero false) x) β := by
  obtain ⟨s,b,e,ex,col'⟩ := source f d
  have mx : G.col x G.zero = mother G s b e := (congrArg (fun t => G.col t G.zero) ex).trans (aliasMother G _ _ _ _)
  rw [mx] at w
  obtain ⟨_,_,⟨t,L,U,A,V,B,_,eq,pre,tag,⟨r,J,y,v,_⟩,_⟩,_⟩ := (chartAt c k).mp w
  obtain ⟨rfl,rfl,rfl⟩ := motherInj eq
  have same := R.succ_injective (Eq.trans (Eq.symm y) col')
  rw [same] at v
  have log := unpack f ((table_iff f _).mpr (chartRegistered c k w))
  refine .inr ⟨_,J,?_,_,_,_,_,L,mx,log,R.M.lt_next _,rfl,tag⟩
  rw [←pre.1 L le_rfl,finitePos]
  dsimp only [Ground.zero,R5TRPropagate.entry]
  rw [f.p.zero,starts R facts,←(firstLaw R facts _).2.2.2]
  exact v

include facts in
theorem nextTag (c : Chart G (cells W) (Rule W F f C P) H) (e : Nest W H f) {n : M.N}
    (r : InUnion W H (event G n true) x) :
    ∃ b, Tag f x (pos f (event G (R.S n) false) x) b := by
  obtain ⟨b,h⟩ := chosenTag c (here G n true) r
  obtain ⟨s,a,_,_,u⟩ := source f ((domainAt W F f x).mp
    (selectedBefore c (here G n true) ((selectedAt W H _ _).mpr r)).1).1
  let j := pos f (event G n true) x
  let k := pos f (event G (R.S n) false) x
  rcases R5TRTrack.view R (R5TRPropagate.entry R (col f x) k) with z|⟨y,z⟩
  · exact ⟨_,.inl ⟨z,rfl⟩⟩
  have a' : R5TRPropagate.entry R (col f x) k = R.S (R.pair (R.left y) (R.right y)) := by
    rwa [R.pair_unpair]
  by_cases d : k = j
  · exact ⟨b,show Tag f x k b from d.symm ▸ h⟩
  rcases h with ⟨z',_⟩|⟨p,J,v,t⟩
  · have t := transfer facts R (P:=fun B z =>
        R5TRPropagate.entry B (B.left z) (B.right z) = B.zero → ¬ B.right z < limit B (B.left z))
      (by unfold R5TRPropagate.entry limit; track_pr) (by
        intro l
        unfold R5TRPropagate.entry limit
        action_std
        intro y' g
        have ne := (profile (Denumerable.ofNat TBMS.Native.Column (RawModel.standardModel.left l)).entries).1 _ g
        rw [y'] at ne; contradiction) (R.pair (col f x) j)
    simp only [R.left_pair,R.right_pair] at t
    have le := le_of_not_gt (t z')
    have eq := le_antisymm (show j ≤ limit R (col f x) by rw [show j = _ from finitePos f n true x]; exact min_le_right _ _) le
    have l : limit R (col f x) ≤ R.S n := le.trans (by rw [show j = _ from finitePos f n true x]; exact min_le_left _ _)
    apply False.elim (d _)
    rw [show k = _ from finitePos f (R.S n) false x,eq]
    exact min_eq_right (l.trans (by rw [R.s]; exact (R.M.lt_next _).le))
  have r' := v
  rw [finitePos] at v
  have neq : index R (col f x) (R.S (R.S n)) ≠ index R (col f x) (R.S n) := by
    unfold k j at d; rwa [finitePos,finitePos] at d
  obtain ⟨rfl,i⟩ := (step R facts v).resolve_right (fun l => neq l.2)
  rw [show k = _ from finitePos f (R.S n) false x,i,←finitePos f n true x] at a'
  rcases nextParent f facts ((slot_of_column R facts u _).trans r')
    ((slot_of_column R facts u _).trans a') with l|⟨l,_⟩
  · obtain ⟨d,o⟩ := e _ n _ _ _ r r' a' l
    exact ⟨d,.inr ⟨_,_,(show R5TRPropagate.entry R (col f x) k = _ by rwa [R.pair_unpair]),o⟩⟩
  exact ⟨b,.inr ⟨_,_,(show R5TRPropagate.entry R (col f x) k = R.S (R.pair (R.left y) (R.right y)) by
    rwa [R.pair_unpair]),by rwa [l]⟩⟩

include facts in
theorem total (d : Chart G (axis W) (Update f) F) (c : Chart G (cells W) (Rule W F f C P) H)
    (e : Nest W H f) (hs : (old G).has s) (v : BeforeCut W F f H s x) :
    ∃ b, (names W).has b ∧ Tag f x (pos f s x) b := by
  suffices ∃ b, Tag f x (pos f s x) b by
    obtain ⟨b,t⟩ := this; exact ⟨b,(memHead W F f d v.1 t).2,t⟩
  rcases R5TRPropagate.view G hs with rfl|⟨k,r,rfl⟩
  · let k := limit R (col f x)
    have l : k ≤ R.S k := by rw [R.s]; exact (R.M.lt_next _).le
    have a := chosenTag c (here G k true) (v.2 _ (here G k true) (prior G _ _))
    have j : pos f (event G k true) x = k := (finitePos _ _ _ _).trans (min_eq_right l)
    rw [lastPos]; rwa [j] at a
  cases r
  · rcases G.ar.pred k with rfl|⟨n,rfl⟩
    · obtain ⟨z,β,h,g⟩ := (domainAt W F f x).mp v.1
      exact ⟨_,writtenTag facts d z h g⟩
    have h := v.2 _ (here G n true) (seqLt G (.inl (G.ar.lt_succ _)))
    rw [f.p.succ]; exact nextTag facts c e h
  have z := chosenTag c (here G k false) (v.2 _ (here G k false) (seqLt G (.inr ⟨rfl,rfl,rfl⟩)))
  simp only [finitePos] at z ⊢; exact z

end
end R5TRBooks
