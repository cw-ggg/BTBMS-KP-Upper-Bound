import R5TRPhysicalCoverCancel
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
open R5TRSplit (raw owner)
/-- All checks are on uncolored numbers with the root cut held fixed. -/
def Steps (R : RawModel M.pred) (K a j d l V n : M.N) :=
  let P := phase R K a j
  (∀ i, raw R (P R.zero) i ≠ R.zero → raw R V i = raw R (P R.zero) i) ∧
  ∀ m, m < n → (∀ i, i < l → raw R V i = raw R (P (R.S m)) i) ∧
    ∀ i, Move R a d (raw R (P m) (R.S i)) (raw R (P (R.S m)) (add R l i))

open OneY.PairPTO OneY.PairPTO.Calibration Encodable Denumerable
open GapStudy.ThreeSort.Arithmetic OmegaY.PTO.Sentence
variable {K a j d l V n b x y : M.N}

include facts in
theorem unmove (p : b < owner R a) (m : Move R a d x y)
    (h : y = R.S (R.S b)) : x = R.S (R.S b) := by
  have ne (u) : R.S u ≠ R.zero := by
    rw [R.z,R.s]; exact ((R.M.zero _).trans_lt (R.M.lt_next _)).ne'
  rcases R5TRTrack.view R x with e|⟨u,e⟩
  · exact (ne _ (h.symm.trans (m.1 e))).elim
  rcases R5TRTrack.view R u with rfl|⟨k,rfl⟩
  · exact (ne _ (R.succ_injective (h.symm.trans (m.2.1 e)))).elim
  have eq := R.succ_injective (R.succ_injective ((m.2.2 k e).symm.trans h))
  have law := transfer facts R (P:=fun B z =>
    R5TRTrack.shift B (B.left z) (B.left (B.right z)) (B.right (B.right z)) < B.left z →
      R5TRTrack.shift B (B.left z) (B.left (B.right z)) (B.right (B.right z)) = B.right (B.right z))
    (by track_pr) (by intro z; unfold R5TRTrack.shift; action_std; unfold TBMSY.BTBMS.NER.bump; split <;> omega)
    (R.pair (owner R a) (R.pair d k))
  simp only [R.left_pair,R.right_pair] at law
  rwa [←eq,law (eq.trans_lt p)]

include facts f in
theorem Steps.reuse (st : Steps R K a j d l V n) (p : b < owner R a)
    (seen : ∃ i, raw R (phase R K a j n) i = R.S (R.S b)) :
    ∃ i, raw R V i = R.S (R.S b) := by
  have low : Simple (numCtx M) (fun t => ∃ i, raw R (phase R K a j t) i = R.S (R.S b)) := by
    refine exN ?_
    intro _ _ _ m _ i
    have h := phaseLow (f:=f) K a j ((num (numId M)).comp m)
    have read := appLow (R:=R) (program_pr pr_token) (h.pair G (num i))
    unfold Ground.pack at read
    rw [f.p.pack] at read
    exact read.eq (Local.Num.const _)
  obtain ⟨k,⟨i,hit⟩,first⟩ := leastNumber G low ⟨n,seen⟩
  have bound : k ≤ n := le_of_not_gt (fun lt => first _ (by rwa [R.less]) seen)
  rcases R5TRTrack.view R k with rfl|⟨t,rfl⟩
  · have ne : R.S (R.S b) ≠ R.zero := by rw [R.z,R.s]; exact ((R.M.zero _).trans_lt (R.M.lt_next _)).ne'
    exact ⟨_,(st.1 i (fun z => ne (hit.symm.trans z))).trans hit⟩
  rw [congrFun R.s t] at bound
  have w := st.2 t ((R.M.next _ _).mp bound)
  rcases lt_or_ge i l with lt|le
  · exact ⟨_,(w.1 i lt).trans hit⟩
  obtain ⟨u,rfl⟩ := R5TRPrice.decompose (R:=R) facts le
  exact (first t (by rw [R.less,R.s]; exact R.M.lt_next _) ⟨_,unmove facts p (w.2 u) hit⟩).elim
end
end R5TRPhysicalCover
