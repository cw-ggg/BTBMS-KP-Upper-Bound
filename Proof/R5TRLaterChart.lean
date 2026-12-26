import R5TRLaterRange
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
namespace R5TRLater
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRAssembly
open R5TRAssembly.Request (allSlots)
open R5WCode Encodable Denumerable
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {facts : Facts M} {a : Start f facts} {r : Span a} {q tok d e : M.R} {s b u j : M.N}


theorem liveParent (a : Start f facts) (w : Written G (axis a.W) a.F (mother G s b d)) :
    ∃ z, Link R (f.p.stateAt s) b z := by
  obtain ⟨tag,h,g⟩ := w
  obtain ⟨_,_,⟨_,_,_,_,_,_,_,eq,_,_,st,_⟩,_⟩ := (chartAt a.writes h).mp g
  obtain ⟨rfl,rfl,_⟩ := motherInj eq
  exact ⟨_,(step_iff f facts _ _ _).mp st⟩

theorem notClosed (facts : Facts M) {z : M.N} (h : Link R (f.p.stateAt s) b z) :
    ¬ Closed f s b := by
  rintro ⟨c,t,e⟩
  obtain ⟨c',_,_,_,v,w,_⟩ := h
  obtain rfl := R.succ_injective (t.symm.trans v)
  have z := transfer facts R (((program_pr pr_first).comp Raw.PR.zero).eq Raw.PR.zero)
    (by intro i; track_std; rfl) R.zero
  rw [e,z,R.s,R.z] at w
  exact (not_lt.mpr (R.M.zero _) (w ▸ R.M.lt_next _))

/-- Only the first edge out of a closed root can be written at the free sign. -/
theorem sameLevel (a : Start f facts) (link : Link R (f.p.stateAt s) u b)
    (same : R.left b = R.left u) :
    (∃ e, Written G (axis a.W) a.F (mother G s u e)) ↔ Closed f s b := by
  constructor
  · rintro ⟨e,tag,h,g⟩
    obtain ⟨_,r,⟨n,L,D,A,E,B,hp,eq,_,_,st,is⟩,past⟩ := (chartAt a.writes h).mp g
    obtain ⟨rfl,rfl,_⟩ := motherInj eq
    obtain rfl := uniqueParent link ((step_iff f facts _ _ _).mp st)
    rcases h with ⟨v,_,rfl⟩|⟨v,_,rfl⟩
    · rcases past with ⟨⟨_,_,_,_,he⟩,_⟩|⟨_,_,_,l⟩
      · have l := (dataInj (motherInj (hp.symm.trans he)).2.2).1
        have eq : L = 0 := l.trans (f.p.zero.trans R.z)
        rw [hp] at r
        rw [eq] at r ⊢
        exact (unpack f r).1
      rcases l with ⟨_,⟨_,_,t⟩|⟨_,_,w,_⟩⟩|⟨_,⟨_,_,t⟩,_⟩
      · exact (G.ar.succ_ne _ (G.numeral_inj (G.pair_eq t).1)).elim
      · exact (w.1 rfl).elim
      exact (G.ar.succ_ne _ (G.numeral_inj (G.pair_eq t).1)).elim
    obtain ⟨_,_,_,_,_,_,_,_,_,_,ht⟩ := sentOfStamp f (α:=v) is
    exact (outside facts same ht).elim
  intro h
  obtain ⟨D,A,p,eq⟩ := beginLog f h
  have zero : (0 : M.N) = G.zero := R.z.symm.trans f.p.zero.symm
  have first : (axis a.W).has (free G (G.numeral G.zero)) := .inl ⟨_,rfl,rfl⟩
  rw [←eq] at link
  obtain ⟨_,_,_,_,_,_,g⟩ := addChild facts a.writes first p ((step_iff f facts _ _ _).mpr link)
    (.inl ⟨_,rfl⟩) (.inl ⟨zero,_,rfl⟩)
  exact ⟨_,_,first,g⟩

/-- For a terminal mother all same-level returns are absent from the
entire chart, including the old writes. -/
theorem noOld {x : M.R} (h : r.mothers.has x) (eq : G.col x G.zero = mother G s b d)
    (link : Link R (f.p.stateAt s) u b) (same : R.left b = R.left u) :
    ¬ Written G (axis a.W) a.F (mother G s u e) := by
  have w := ((domainAt _ _ _ _).mp (r.sound.source x h.1.1)).2
  rw [eq] at w
  obtain ⟨_,l⟩ := liveParent a w
  exact fun g => notClosed facts l ((sameLevel a link same).mp ⟨_,g⟩)
end
end R5TRLater
