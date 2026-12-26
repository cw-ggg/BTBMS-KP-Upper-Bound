import R5TRHigherNative
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5TRHigher
open OneY.PairPTO.ACA GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5TRClock R5TRClock.Words
noncomputable section
variable {M : Model} {G : Ground M} {A : Axis M} {z u v c q a b : M.R}

/-- A normalized append at the first strictly smaller letter, with end padding. -/
def Push (G : Ground M) (A : Axis M) (z u c v : M.R) :=
  ∃ i, wins G A u v i ∧ G.col v i = c ∧ ∀ j, M.pred lessIndex i j → G.col v j = z

theorem lastKey (least : ∀ x, A.has x → ¬ A.lt x z)
    (du : has G A z u) (dv : has G A z v) (p : Push G A z u c q)
    (r : Push G A z v a q) : c = a := by
  obtain ⟨i,⟨_,l⟩,rfl,e⟩ := p
  obtain ⟨j,⟨_,m⟩,rfl,f⟩ := r
  rcases triN G i j with t|rfl|t
  · exact (least _ (dv.1 j) (by rwa [e _ t] at m)).elim
  · rfl
  exact (least _ (du.1 i) (by rwa [f _ t] at l)).elim

/-- An overshooting append must use a strictly larger letter than the
last letter of a threshold actually attained by another row. -/
theorem overshoot (h : Paid A) (least : ∀ x, A.has x → ¬ A.lt x z)
    (du : has G A z u) (dv : has G A z v) (dq : has G A z q)
    (endQ : Push G A z b c q) (p : Push G A z u a v)
    (lo : (axis G A z).lt u q) (hi : (axis G A z).lt q v) : A.lt c a := by
  obtain ⟨i,⟨_,_⟩,rfl,f⟩ := endQ
  obtain ⟨k,⟨sameUV,_⟩,rfl,e⟩ := p
  obtain ⟨j,s,t⟩ := hi
  have jk : j = k := by
    rcases triN G j k with l|l|l
    · have m : (axis G A z).lt q u := ⟨j,fun d r => (s d r).trans
        (sameUV _ (G.ar.linear.trans _ _ _ r l)).symm,by rwa [sameUV _ l]⟩
      have ord := Words.linear G A z h
      exact (ord.irrefl _ dq (ord.trans _ _ _ dq du dq m lo)).elim
    · exact l
    exact (least _ (dq.1 j) (by rwa [e _ l] at t)).elim
  subst j
  rcases triN G k i with l|rfl|l
  · rcases h.order.tri _ _ (dq.1 i) (dq.1 k) with r|r|r
    · exact h.order.trans _ _ _ (dq.1 i) (dq.1 k) (dv.1 k) r t
    · rwa [r]
    exact (dq.2.1 _ _ l r).elim
  · exact t
  obtain ⟨d,g,r⟩ := lo
  rcases triN G d k with m|rfl|m
  · exact (h.order.irrefl _ (du.1 d) (by rwa [s _ m,←sameUV _ m] at r)).elim
  · exact (least _ (du.1 _) (by rwa [f _ l] at r)).elim
  exact (least _ (du.1 _) (by rwa [f _ (G.ar.linear.trans _ _ _ l m)] at r)).elim
end
end R5TRHigher
