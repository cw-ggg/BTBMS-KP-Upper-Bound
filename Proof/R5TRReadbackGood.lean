import R5TRReadbackLetters

/-! The replacement argument of §5 uses the internal position of a chosen
term. The length of the prefix need not be standard. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TRReadback
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local R5TRClock
open OmegaY.PTO.Gap.SetTree (Term)
open OneY.PairPTO.ACA (lessIndex)
noncomputable section
variable {M : Model} {G : Ground M} {P B : Axis M}

theorem dropOne (G : Ground M) (q : M.R) :
    ∃ v, ∀ j, G.col v j = G.col q (G.succ j) := by
  obtain ⟨v,e⟩ := G.of_bits (P:=fun i j => M.lower j (G.col q (G.succ i)))
    (fun a b => (num b).mem (G.col_def (Real.const q) ((num a).next G)))
  exact ⟨v,fun i => M.real_ext (e i)⟩

theorem cons (G : Ground M) (x q : M.R) :
    ∃ v, G.col v G.zero = x ∧ ∀ j, G.col v (G.succ j) = G.col q j := by
  obtain ⟨v,e⟩ := G.of_bits (P:=fun i j => (i = G.zero ∧ M.lower j x) ∨
    ∃ k, i = G.succ k ∧ M.lower j (G.col q k)) (by
      intro X Γ i j a b
      refine ((Simple.eq a (Term.const _)).and (Simple.mem b (Term.const _))).or (exN ?_)
      intro Y Δ π h k t
      exact ((num (h.num a)).eq ((num t).next G)).and
        ((num (h.num b)).mem (G.col_def (Real.const q) (num t))))
  refine ⟨v,M.real_ext fun j => (e _ _).trans ?_,fun i => M.real_ext fun j => (e _ _).trans ?_⟩
  · constructor
    · rintro (⟨_,a⟩|⟨_,h,_⟩)
      · exact a
      exact (G.ar.succ_ne _ h.symm).elim
    exact fun a => .inl ⟨rfl,a⟩
  constructor
  · rintro (⟨h,_⟩|⟨k,h,a⟩)
    · exact (G.ar.succ_ne _ h).elim
    rwa [G.ar.succ_inj h]
  exact fun a => .inr ⟨i,rfl,a⟩

def Transitive (P : Axis M) := ∀ x y z, P.has x → P.has y → P.has z → P.lt x y → P.lt y z → P.lt x z

theorem replace {s : M.R} (d : P.Defined) (tr : Transitive P) (hs : Stream G P.has P.lt s)
    (i : M.N) : ∀ q, Stream G P.has P.lt q → P.lt (G.col s G.zero) (G.col q i) →
      ∃ v, Stream G P.has P.lt v ∧ Words.same G v q i ∧ G.col v i = G.col s G.zero := by
  let p (n : M.N) := ∀ q, Stream G P.has P.lt q → P.lt (G.col s G.zero) (G.col q n) →
      ∃ v, Stream G P.has P.lt v ∧ Words.same G v q n ∧ G.col v n = G.col s G.zero
  have low : Simple (numCtx M) p := by
    refine allR ?_
    intro X Γ π h q t
    have n := num (h.num (numId M))
    refine (streamLow G P d t).imp (((Real.const _).binary (G.col_def (real t) n) d.lt).imp (exR ?_))
    intro Y Δ ρ k v b
    exact (streamLow G P d b).and ((Words.sameLow G (real b) (real (k.real t)) (n.comp k)).and
      ((G.col_def (real b) (n.comp k)).eq (Real.const _)))
  refine G.induction low (fun _ _ _ => ⟨s,hs,fun _ l => (G.ar.zero _ l).elim,rfl⟩) ?_ i
  intro j ih q h l
  obtain ⟨u,e⟩ := dropOne G q
  have hu : Stream G P.has P.lt u :=
    ⟨fun k => by rw [e]; exact h.1 _,fun k => by rw [e,e]; exact h.2 _⟩
  obtain ⟨v,hv,m,r⟩ := ih u hu (by rwa [e])
  obtain ⟨w,z,t⟩ := cons G (G.col q G.zero) v
  refine ⟨w,⟨?_,?_⟩,?_,by rwa [t]⟩
  · intro k
    rcases G.ar.pred k with rfl|⟨k,rfl⟩
    · rw [z]; exact h.1 _
    rw [t]; exact hv.1 _
  · intro k
    rcases G.ar.pred k with rfl|⟨k,rfl⟩
    · rw [t,z]
      rcases G.ar.pred j with rfl|⟨a,rfl⟩
      · rw [r]; exact tr _ _ _ (hs.1 _) (h.1 _) (h.1 _) l (h.2 _)
      have before : M.pred lessIndex G.zero (G.succ a) := by
        rcases Words.triN G G.zero a with f|f|f
        · exact G.ar.linear.trans _ _ _ f (G.ar.lt_succ _)
        · rw [f]; exact G.ar.lt_succ _
        exact (G.ar.zero _ f).elim
      rw [m _ before,e]; exact h.2 _
    rw [t,t]; exact hv.2 _
  intro k a
  rcases G.ar.pred k with rfl|⟨k,rfl⟩
  · exact z
  have before : M.pred lessIndex k j := by
    rcases Words.beforeNext G a with b|b
    · exact G.ar.linear.trans _ _ _ (G.ar.lt_succ _) b
    rw [←b]; exact G.ar.lt_succ _
  rw [t,m k before,e]

theorem good {q x : M.R} {i : M.N} (d : P.Defined) (tr : Transitive P)
    (h : Chosen G B P q) (a : P.has x) (l : P.lt x (G.col q i))
    (small : B.lt x (G.col q i)) : GoodAt G P x := by
  refine ⟨a,?_⟩
  rintro ⟨s,hs,rfl⟩
  obtain ⟨v,hv,m,r⟩ := replace d tr hs i q h.1 l
  exact h.2 v hv i ⟨m,by rwa [r]⟩
end
end R5TRReadback
