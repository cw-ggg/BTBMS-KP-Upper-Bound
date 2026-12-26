import R5TRBooksReach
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
variable {W F f} {C H : M.F} {P : Axis M} {s x q tok α : M.R}

include facts in
theorem lastTag (c : Chart G (axis W) (Update f) F)
    (h : M.upper x (domain W F f)) (cmp : M.F) :
    Tag f x (pos f (last G) x) (stamp G α) ↔
      ((fullTarget f (axisPaid W) F (grade G 0) cmp).row α).has x := by
  obtain ⟨d,w⟩ := (domainAt W F f x).mp h
  obtain ⟨s,b,e,ex,r⟩ := source f d
  have mx : G.col x G.zero = mother G s b e :=
    (congrArg (fun t => G.col t G.zero) ex).trans (aliasMother G _ _ _ _)
  rw [mx] at w
  obtain ⟨β,u,y⟩ := w
  obtain ⟨_,L,U,A,z,eq⟩ := chartRegistered c u y
  obtain ⟨rfl,rfl,rfl⟩ := motherInj eq
  have align (k) := queried W f facts (mother G s (R.M.atIndex U L) (data G L U A)) α k
  rw [fullAt (axisPaid W) c,lastPos,Tag,mx]
  constructor
  · rintro (⟨_,e⟩|⟨k,J,v,t⟩)
    · exact (notAbsent W (stamped W _) e).elim
    have a : f.At s (R.M.atIndex U L) (limit R (col f x)) k J :=
      (slot_of_column R facts r _).trans v
    exact ⟨s,L,U,A,_,⟨β,u,y⟩,firstPositive facts r a,
      (label W f facts z a).mp ((align k).mpr t),ex⟩
  rintro ⟨s',L',U',A',l,_,_,t,v⟩
  obtain ⟨rfl,_,jl,ad⟩ := nameInj (ex.symm.trans v)
  obtain ⟨rfl,rfl,rfl⟩ := dataInj ad
  subst l
  obtain ⟨i,J,li,tag,a⟩ := t
  exact .inr ⟨_,J,(slot_of_column R facts r _).symm.trans a,
    (align _).mp ((label W f facts z a).mpr ⟨i,J,li,tag,a⟩)⟩

theorem firstBefore (w : HasW G) : BeforeCut W F f H (event G G.zero false) x ↔
    M.upper x (domain W F f) := by
  rw [←beforeAt W F f w H H W.signs x,firstDomain _ w]; rfl

include facts in
theorem start (w : HasW G) (c : Chart G (axis W) (Update f) F)
    (t : G.edge (tokens W F) q tok) (H C : M.F) :
    (fibre W F f C H w (stamp G (G.pair q tok))).row (event G G.zero false) =
      (bottom W F f (relation f C (event G G.zero false))).row q := by
  rw [fibreAt]
  refine axisEq ?_ (fun x y => (relationAt f C _ q x y).symm)
  intro x
  rw [actualBottom facts c _ t]
  change BeforeCut _ _ _ _ _ _ ∧ Tag _ _ _ _ ↔ _
  rw [firstBefore w]
  constructor
  · rintro ⟨h,b⟩
    obtain ⟨d,β,u,r⟩ := (domainAt W F f x).mp h
    have e := unique facts (memHead W F f c h b) (memHead W F f c h (writtenTag facts c d u r))
    exact ⟨d,e.symm ▸ r⟩
  rintro ⟨d,r⟩
  exact ⟨(domainAt W F f x).mpr ⟨d,_,stamped W _,r⟩,writtenTag facts c d (stamped W _) r⟩

include facts in
theorem stop (w : HasW G) (c : Chart G (axis W) (Update f) F) (α : M.R) (H C : M.F) :
    (fibre W F f C H w (stamp G α)).row (last G) =
      (finish W F f (live W F f H w) (relation f C (last G))).row α := by
  rw [fibreAt]
  refine axisEq ?_ (fun x y => (relationAt f C _ α x y).symm)
  intro x
  rw [finishAt,liveAt]
  exact and_congr_right fun h => lastTag facts c h.1 _

end
end R5TRBooks
