import R5TRRegistrationCompare
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRRegistration
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5WCode Encodable Denumerable
open OmegaY.PTO.Gap.SetTree (Term pair_inj)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R)

/- The native row, before the §5 frozen renaming of earlier references. -/
def Read (t x : M.R) := ∃ s b l d k H, t = name G s b l d ∧ f.At s b l k H ∧ x = G.numeral H

theorem readLow : Binary (M:=M) (Read f) := by
  intro _ _ _ _ t x
  refine exN ?_
  intro _ _ _ p _ s
  refine exN ?_
  intro _ _ _ q _ b
  refine exN ?_
  intro _ _ _ r _ l
  refine exR ?_
  intro _ _ _ v _ d
  refine exN ?_
  intro _ _ _ e _ k
  refine exN ?_
  intro _ _ _ z _ h
  have a := e.trans z
  have i := v.trans a
  have j := r.trans i
  have u := q.trans j
  have m' := p.trans u
  have s' := num (u.num s)
  have b' := num (j.num b)
  have l' := num (i.num l)
  exact ((real (m'.real t)).eq (nameLow s' b' l' (real (a.real d)))).and
    ((f.atLow s' b' l' (num (z.num k)) (num h)).and
    ((real (m'.real x)).eq ((num h).numeral G)))

def rawRows : Rows G := ⟨table f,(binary_family G (readLow f)).choose,nativeCmp f⟩

theorem rawAt (p : M.R) (j : M.N) (x : M.R) : (rawRows f).At p j x ↔
    Registered f p ∧ ∃ s b d k H, p = mother G s b d ∧ f.At s b j k H ∧ x = G.numeral H := by
  unfold Rows.At rawRows
  rw [table_iff,(binary_family G (readLow f)).choose_spec]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨s,b,l,d,k,H,e,a,y⟩
    obtain ⟨u,v⟩ := G.pair_eq e
    obtain rfl := G.numeral_inj v
    exact ⟨s,b,d,k,H,u,a,y⟩
  rintro ⟨s,b,d,k,H,rfl,a,y⟩
  exact ⟨s,b,_,d,k,H,rfl,a,y⟩

theorem internalBound (facts : Facts M) (p : M.R) : ∃ b, ∀ s a d j k H,
    Registered f p → p = mother G s a d → f.At s a j k H → M.pred lessIndex j b := by
  by_cases e : Registered f p
  · obtain ⟨s,L,D,A,z,rfl⟩ := e
    obtain ⟨c,t⟩ := (z.live facts).2.2
    refine ⟨program pr_count R c,?_⟩
    intro i a d j k H _ q y
    obtain ⟨rfl,rfl,rfl⟩ := motherInj q
    exact rowLength f facts t y
  exact ⟨G.zero,fun _ _ _ _ _ _ h => (e h).elim⟩

theorem nativeKey {x : M.R} (u : (rawRows f).colors.has x) : ∃ H, x = G.numeral H := by
  obtain ⟨_,_,a⟩ := u
  obtain ⟨_,_,_,_,_,H,_,_,e⟩ := (rawAt f _ _ _).mp a
  exact ⟨H,e⟩

theorem nativeFinite (facts : Facts M) : (rawRows f).FiniteRows := by
  constructor
  · intro p
    obtain ⟨b,t⟩ := internalBound f facts p
    refine ⟨b,fun j x h => ?_⟩
    obtain ⟨e,s,a,d,k,H,w,y,_⟩ := (rawAt f _ _ _).mp h
    exact t _ _ _ _ _ _ e w y
  · intro p j x y u v
    obtain ⟨_,s,a,d,k,H,rfl,z,rfl⟩ := (rawAt f _ _ _).mp u
    obtain ⟨_,i,b,e,q,J,w,g,rfl⟩ := (rawAt f _ _ _).mp v
    obtain ⟨rfl,rfl,rfl⟩ := motherInj w
    have l := congrArg R.right (R.succ_injective (Eq.trans (Eq.symm z) g))
    rw [R.right_pair,R.right_pair] at l
    rw [l]
  constructor
  · intro x h
    obtain ⟨a,rfl⟩ := nativeKey f h
    exact fun e => (laws R facts a a a).1 ((nativeAt f _ _).mp e)
  · intro x y z u v w
    obtain ⟨a,rfl⟩ := nativeKey f u
    obtain ⟨b,rfl⟩ := nativeKey f v
    obtain ⟨c,rfl⟩ := nativeKey f w
    exact fun l t => (nativeAt f _ _).mpr ((laws R facts a b c).2.1
      ((nativeAt f _ _).mp l) ((nativeAt f _ _).mp t))
  intro x y u v
  obtain ⟨a,rfl⟩ := nativeKey f u
  obtain ⟨b,rfl⟩ := nativeKey f v
  rcases (laws R facts a b b).2.2 with l|l|l
  · exact .inl ((nativeAt f _ _).mpr l)
  · exact .inr (.inl (congrArg G.numeral l))
  exact .inr (.inr ((nativeAt f _ _).mpr l))

def rows (n : ℕ) := f.rows n (rawRows f)

theorem sources (n : ℕ) : f.Certified n (rows f n) := f.certified n _

theorem finite (facts : Facts M) (n : ℕ) : (rows f n).FiniteRows :=
  f.finite n (nativeFinite f facts)

theorem offered {s b l k H : M.N} {d : M.R} {n : ℕ} (r : Registered f (mother G s b d))
    (h : f.At s b l k H) (v : (readings path).level H = grade G n) :
    (rows f n).At (mother G s b d) l (G.numeral H) :=
  f.retainSlot ((rawAt f _ _ _).mpr ⟨r,s,b,d,k,H,rfl,h,rfl⟩) h v

end
end R5TRRegistration
