import R5TRPriceContext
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
variable {D : Frozen G} {u v z w : M.R} {d : M.N}

/-- The sequence starts with the first nonempty phase. All comparison
bounds use the same original sender word v and the same cut. -/
def Cover (D : Frozen G) (R : RawModel M.pred) (d : M.N) (u v : M.R) :=
  ∃ l w z n, Legal D w ∧ ¬ D.Lt v w ∧ ¬ D.Lt v (G.col z G.zero) ∧ D.Lt v (G.col z n) ∧
    (∀ j, j ≤ n → Legal D (G.col z j)) ∧
    ∀ j, j < n → Insert G R d l u (G.col z j) w (G.col z (G.succ j))

theorem Cover.strict (h : Cover D R d u v) (facts : Facts M) (f : Frame path R)
    (a : Legal D u) (b : Legal D v) : D.Lt u v := by
  obtain ⟨l,w,z,n,hw,upper,base,last',legal,step'⟩ := h
  have low : Simple (numCtx M) (fun i => D.Lt v (G.col z i)) :=
    (Real.const v).binary (G.col_def (Real.const z) (num (numId M))) D.ltLow
  obtain ⟨k,g,first⟩ := leastNumber G low ⟨n,last'⟩
  rcases G.ar.pred k with rfl|⟨j,rfl⟩
  · exact (base g).elim
  have bound : G.succ j ≤ n := le_of_not_gt (fun h' => first _ (by rw [R.less]; exact h') last')
  have prev : ¬D.Lt v (G.col z j) := first j (G.ar.lt_succ _)
  have lt : j < n := by
    change G.ar.raw.S j ≤ n at bound
    rw [f.p.succ,R.s] at bound
    exact (R.M.next _ _).mp bound
  have ord := lexOrder D
  have cross : D.Lt w (G.col z (G.succ j)) := by
    rcases ord.tri _ _ hw b with k|rfl|k
    · exact ord.trans _ _ _ hw b (legal _ bound) k g
    · exact g
    exact (upper k).elim
  have p := legal _ lt.le
  have key := (step' j lt).reflect facts a p hw cross
  rcases ord.tri _ _ p b with t|t|t
  · exact ord.trans _ _ _ a p b key t
  · rwa [←t]
  exact (prev t).elim

end
end R5TRPrice
