import R5TRFibresSeed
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

def Sorted (R : RawModel M.pred) (tag : M.R) := ∀ s L U A,
  G.edge F tag (mother G s (R.M.atIndex U L) (data G L U A)) →
    ∀ i, i < L → (axis W).has (G.col A i) ∧
      (G.col A i = tag ∨ (axis W).lt (G.col A i) tag) ∧
      ∀ j, j < i → (axis W).lt (G.col A j) (G.col A i)

include f in
theorem sortedLow : Unary (M:=M) (Sorted W F R) := by
  intro _ _ _ t
  unfold Sorted
  simp only [←R.less]
  refine allN ?_
  intro _ _ _ p _ s
  refine allN ?_
  intro _ _ _ q _ l
  refine allN ?_
  intro _ _ _ k _ u
  refine allR ?_
  intro _ _ _ r _ a
  have d := k.trans r
  have o := q.trans d
  have n := num (d.num l)
  have v := num (r.num u)
  have b := real ((p.trans o).real t)
  refine (b.edge G (motherLow G (num (o.num s)) (idxLow f v n) (dataLow G n v (real a)))
    (Term.const _)).imp (allN ?_)
  intro _ _ _ z _ i
  have c := G.col_def (real (z.real a)) (num i)
  have e := (axisPaid W).low
  refine ((num i).lt (n.comp z)).imp ((c.unary e.has).and
    (((c.eq (b.comp z)).or (c.binary (b.comp z) e.lt)).and (allN ?_)))
  exact fun _ w _ j => ((num j).lt (num (w.num i))).imp
    ((G.col_def (real ((z.trans w).real a)) (num j)).binary (c.comp w) e.lt)

variable {W F f}

theorem sorted (c : Chart G (axis W) (Update f) F) :
    ∀ t, (axis W).has t → Sorted W F R t := by
  have a := axisPaid W
  refine a.wf.simple G.low (sortedLow W F f (realId M)) ?_
  intro t ht ih s L U A h i li
  obtain ⟨_,_,⟨_,n,D,B,_,_,rfl,e,p,g,_,_⟩,old⟩ := (chartAt c ht).mp h
  obtain ⟨rfl,_,v⟩ := motherInj e
  obtain ⟨rfl,rfl,rfl⟩ := dataInj v
  have prev (j) (l : j < n) : (axis W).has (G.col A j) ∧ (axis W).lt (G.col A j) t ∧
      ∀ k, k < j → (axis W).lt (G.col A k) (G.col A j) := by
    rcases old with ⟨⟨_,_,_,_,u⟩,_⟩|⟨b,y,hb,lt⟩
    · have z := (dataInj (motherInj u).2.2).1.trans (f.p.zero.trans R.z)
      exact (not_lt.mpr (R.M.zero j) (z ▸ l)).elim
    obtain ⟨m',r,w⟩ := ih b hb lt _ _ _ _ y j l
    rw [←p.2 j l]
    refine ⟨m',r.elim (fun e' => e'.symm ▸ lt) (fun o => a.order.trans _ _ _ m' hb ht o lt),?_⟩
    intro k lk
    rw [←p.2 k (lk.trans l)]
    exact w k lk
  rcases R.M.cleave li with l|rfl
  · exact ⟨(prev i l).1,.inr (prev i l).2.1,(prev i l).2.2⟩
  rw [g]; exact ⟨ht,.inl rfl,fun j l => (prev j l).2.1⟩

include facts in
theorem ordered (c : Chart G (axis W) (Update f) F) {p b d : M.R} {k j : M.N}
    (w : Written G (axis W) F p) (r : Ref f p k b) (t : Ref f p j d) (l : j < k) :
    (axis W).lt d b := by
  obtain ⟨s,L,U,A,i,rfl,log,v,rfl,rfl⟩ := r
  obtain ⟨_,_,_,_,u,e,_,h,rfl,rfl⟩ := t
  obtain ⟨rfl,_,z⟩ := motherInj e
  obtain ⟨rfl,rfl,rfl⟩ := dataInj z
  obtain ⟨a,ha,y⟩ := w
  apply (sorted c a ha _ _ _ _ y i v).2.2
  rw [R.s] at l
  have q := (R.M.next _ _).mp (R.M.lt_next_iff.mp l)
  rcases lt_trichotomy u i with k'|rfl|k'
  · exact k'
  · exact (lt_irrefl _ q).elim
  exact (not_lt.mpr ((log.record facts).increasing facts _ _ k' h.le).le q).elim

end
end R5TRBooks
