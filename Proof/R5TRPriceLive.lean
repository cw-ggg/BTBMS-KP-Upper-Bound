import R5TRPriceAbsent
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRPrice
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks
open scoped R5WCode
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {X : Type} {Γ : Ctx M X}
  {W : Window G} {F H C : M.F} {P : Axis M} {x y z q tok t : M.R}
variable {v b u : M.R} {L : M.F} {w : HasW G}

omit [LinearOrder M.N] [Zero M.N] in
theorem noFree {b tok : M.R} (W : Window G) : ¬(axis W).lt b (free G tok) := by
  rintro (⟨_,⟨_,_,e⟩|⟨_,_,p,_⟩⟩|⟨_,⟨_,_,e⟩,_⟩)
  · exact G.ar.succ_ne _ (G.numeral_inj (G.pair_eq e).1)
  · exact p.1 rfl
  exact G.ar.succ_ne _ (G.numeral_inj (G.pair_eq e).1)

/-- Every written strict ancestor on a written log hosts a nonempty height.
Only the very first link could have been free, before any write. -/
theorem liveSlot (facts : Facts M) (c : Chart G (axis W) (Update f) F)
    (dx : M.upper x (domain W F f)) (dy : M.upper y (domain W F f))
    (anc : Ancestor f x y) : ∃ j p J, j < program pr_count R (col f y) ∧
      R5TRPropagate.entry R (col f y) j = R.S (R.pair p J) ∧ J ≠ R.zero := by
  obtain ⟨s,n,D,A,i,E,B,ex,l,lt,_,ey⟩ := anc
  obtain ⟨_,a,ha,g⟩ := (domainAt W F f _).mp dx
  obtain ⟨st,b,hb,h⟩ := (domainAt W F f _).mp dy
  rw [ey] at h
  rw [ex] at g
  obtain ⟨_,_,⟨_,r,_,_,_,_,_,eq,_⟩,_⟩ := (chartAt c hb).mp h
  have i0 : 0 < i := by
    rw [(dataInj (motherInj eq).2.2).1]
    exact (R.M.zero r).trans_lt (R.M.lt_next _)
  obtain ⟨⟨u,v,co,first,res⟩,_,_,_,issued'⟩ := l.2 i lt
  have before := (sorted c a ha _ _ _ _ g i lt).2.2 _ i0
  obtain ⟨_,_,_,_,_,j,_,p,J,_,_,src,inside⟩ := issued'.resolve_left (by
    rintro ⟨t,e⟩; rw [e] at before; exact noFree W before)
  obtain ⟨_,_,_,eq',col'⟩ := source f st
  have mx := (congrArg (fun z => G.col z G.zero) eq').trans (aliasMother G _ _ _ _)
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (ey.symm.trans mx)
  have rlt := rowLength f facts col' src
  rw [R.less] at rlt
  refine ⟨j,p,J,rlt,(slot_of_column R facts col' _).symm.trans src,?_⟩
  have dst := slot_of_column R facts co (program pr_skip R u)
  rw [←(firstLaw R facts u).2.2.2,first] at dst
  obtain ⟨e,w,z⟩ := f.returned facts src inside (l:=program pr_skip R u) (J:=v) dst res
  have lower := falls path facts s (addr R (R.M.atIndex D i) j)
    (addr R (program pr_relative R (R.pair (R.pair (R.M.atIndex D i) j)
      (R.M.atIndex D (R.M.S i)))) (program pr_skip R u))
  dsimp only at lower
  rw [e,w,z] at lower
  intro bad
  have zero : (readings path).level J = G.zero :=
    (R5TRRank.equations facts G J).1 (bad.trans f.p.zero.symm)
  rw [zero] at lower
  exact G.ar.zero _ (lower rfl)

theorem liveAncestor (facts : Facts M) (c : Chart G (axis W) (Update f) F)
    (dx : M.upper x (domain W F f)) (dy : M.upper y (domain W F f))
    (anc : Ancestor f x y) {k : M.N} {r : Bool} :
    ¬Tag f y (R5TRBooks.pos f (event G k r) y) (absent G) := by
  intro tag
  obtain ⟨j,p,J,lt,e,ne⟩ := liveSlot facts c dx dy anc
  have z := (exhausted facts c dy tag).1
  rw [←z,finitePos] at lt
  exact ne ((emptyIff R facts _ _ _ _ e).1 (lt.trans_le (min_le_right _ _)))

/-- A written occurrence with its actual mother selected at this finite
cut rules out badness of the entire absent fibre, for any comparison. -/
theorem noAbsent (facts : Facts M) (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C P) H) {k j : M.N} {r : Bool}
    (dx : M.upper x (domain W F f)) (oldTag : Tag f x j (stamp G (G.pair q tok)))
    (family : Family W H (event G k r) q) :
    ¬Bad G (Row W F f C H (event G k r) (absent G)) := by
  have start := selectedParent facts c dx oldTag family
  obtain ⟨b,y,hb,sel,anc,tag,first⟩ := initialAncestor facts c h (here G _ _) start
  have dy := (selectedBefore h (here G _ _) ((selectedAt W H _ _).mpr ⟨b,hb,sel⟩)).1
  rcases hb with e|e
  · change b = absent G at e
    rw [e] at tag
    exact (liveAncestor facts c dx dy anc tag).elim
  exact first _ (.inl rfl) (.inl ⟨rfl,.inl e⟩)

end
end R5TRPrice
