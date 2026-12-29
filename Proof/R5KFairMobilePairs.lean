import R5KFairMobilePairsResidual
set_option autoImplicit false
noncomputable section
namespace R5KFairMobilePairs
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobile Point
open R5KLowerRestart.FairRun (X)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded

open R5KLowerRestart.FairRun (graph order)
open R5KFairOrdinal (Used)

variable {o : OrderD} {Q : Declared.Order} {F : Set Formula} {L m : ℕ}

abbrev sep (q : Formula) := Formula.ex 2 (Source.sep q)

def Joint (o : OrderD) (d : Tree F false true [goal Q]) (L : ℕ)
    (q : Formula) (σ : ℕ → U) := ∃ ρ i p τ u w v f,
    sep p ∈ F ∧ Used (sep p) d ∧ Matrix true p ∧ ¬p.free false 2 ∧
    Missing u p ∧ (picked u p).Infinite ∧
    Result o ρ Q i L w (sep p) τ u ∧
    (∃ j ∈ (tr id true (sep p)).params, (read (τ j)).pts ≠ []) ∧
    Step o ρ w v L (L+13) f ∧ Core body o ρ Q i L v ∧ Pay v (bank L (L+13)) ∧
    No body o ρ v (tr (out σ) true (sep q)) ∧
    Trace body o ρ L (L+13) v (tr (out σ) true (sep q)) ∧
    No body o ρ v (tr (shift f ∘ τ) true (sep p)) ∧
    Trace body o ρ L (L+13) v (tr (shift f ∘ τ) true (sep p))

/-- The first instance is chosen at minimal width. Every later walk can
be extended one step to test its closed coding in the very same body. -/
theorem analyse (d : Tree F false true [goal Q]) (ht : d.height+1 < m) (cuts : d.cuts < m)
    (no : ¬graph.Script o Q) :
    ∃ q σ, Used (sep q) d ∧ sep q ∈ F ∧ Matrix true q ∧ ¬q.free false 2 ∧
      Missing σ q ∧ size (sep q) ≤ width Q m ∧ ∀ L ≥ width Q m, Joint o d L q σ := by
  obtain ⟨_,_,_,mem,r,_,_,σ,x⟩ := (alternative o d ht cuts le_rfl).resolve_left no
  cases x.badSource with
  | sep q a b e =>
    refine ⟨q,σ,r,mem,a,b,e,x.small,fun L cap => ?_⟩
    obtain ⟨ρ,i,_,h,y,w,τ,u,z⟩ := (alternative o d ht cuts cap).resolve_left no
    cases z.badSource with
    | sep p t j g =>
      obtain ⟨v,f,s,n,l⟩ := negative (k := L+13) x.src x.badSource.falseAt z.lose z.paid
        (x.small.trans cap) (by have := x.small; omega)
      have k := carry z.neg s z.small
      refine ⟨ρ,i,p,τ,u,w,v,f,h,y,t,j,g,g.infinite,z,z.usedExtra,s,z.move s,s.paid,n,l,k,?_⟩
      let A := tr id true (sep p)
      have eq : A.map (shift f ∘ τ) = tr (shift f ∘ τ) true (sep p) := by
        unfold A; rw [tr_map,comp_id]
      rw [← eq]
      exact track A s.lose s.paid z.small (lt_of_le_of_lt z.small (by omega))
        (fun i => available s.toKeep (z.avail i)) (by rw [eq]; exact k)

theorem frontier (ac : Acc BTBMS.Std.lt tip) : Bare.pto Schema.KNamed < rho ac ∨
    ∃ Q : Declared.Order, Bare.proves Schema.KNamed Q ∧ ¬graph.Script (order ac) Q ∧
      (∃ (F : Set Formula) (d : Tree F false true [goal Q]) (m : ℕ), F.Finite ∧ F ⊆ Source.theory ∧
        2 ≤ m ∧ d.height+1 < m ∧ d.cuts < m) ∧
      ∀ {F : Set Formula} (d : Tree F false true [goal Q]) (m : ℕ), d.height+1 < m → d.cuts < m →
        ∃ q σ, Used (sep q) d ∧ sep q ∈ F ∧ Matrix true q ∧ ¬q.free false 2 ∧
          Missing σ q ∧ size (sep q) ≤ width Q m ∧ ∀ L ≥ width Q m, Joint (order ac) d L q σ := by
  classical
  by_cases h : ∃ Q, Bare.proves Schema.KNamed Q ∧ ¬graph.Script (order ac) Q
  · obtain ⟨Q,pr,no⟩ := h
    exact .inr ⟨Q,pr,no,finite_budget (root_of_proof Q pr),fun d _ a b => analyse d a b no⟩
  push Not at h
  letI := order ac
  have common : Bare.pto Schema.KNamed ≤ Graph.pos (order ac) graph.a := by
    apply Bare.pto_le
    intro Q pr
    obtain ⟨_,A,r,n,k,c,p⟩ := h Q pr
    obtain ⟨x,v,l,m,e⟩ := graph.pair n
    have inc : StrictMono (Graph.pos (order ac)) := fun _ _ t => (Ordinal.typein_lt_typein _).mpr t
    exact (Arena.read r inc c (p x v l e)).trans (Order.succ_le_iff.mpr (inc m))
  exact .inl (common.trans_lt ((Ordinal.typein_lt_type _ graph.a).trans_le
    (R5KLowerRestart.FairRun.fits ac)))

end R5KFairMobilePairs
