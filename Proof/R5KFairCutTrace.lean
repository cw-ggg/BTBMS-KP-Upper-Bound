import R5KFairCutTraceCompile
import R5KFairCutTraceCompress
set_option autoImplicit false
noncomputable section
namespace R5KFairCutTrace
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobilePairs
open R5KFairMobile (Point Pairs Board startBoard om)
open R5KLowerRestart.FairRun (X graph)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairAudit R5KFairSimultaneous R5KFairSelect
open R5KWorlds (rank)
variable {α : Type} {w v u : World} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {i L m k n q : ℕ} {f g : X → X} {x : X} {A : N α} {σ : α → U} {τ : α → Obj}
  {a c : α} {F : Set Formula} {Γ : List (N α)} {s : Site} {r : List Bool}
open R5KLowerRestart.FairRun (order)
theorem spectrum (ac : Acc BTBMS.Std.lt tip) : Bare.pto Schema.KNamed < rho ac ∨
    ∃ (Q : Declared.Order) (i : ℕ), Bare.proves Schema.KNamed Q ∧ Inc (order ac) graph.a < Q.otp ∧
      Inc (order ac) graph.a = rank Q i ∧ ¬graph.Script (order ac) Q ∧ (∃ F, Essential Q F) ∧
      ∀ {m L}, R5KFairCompile.width Q m ≤ L → ∀ (p t : D) (l : p < t), t < graph.a →
        Edge (bank L (fuel L m + 9)) p.val t.val →
        ∃ v, Joint (order ac) Q i L m (single i p t l) v := by
  rcases R5KFairSelect.spectrum ac with b|⟨Q,i,p,h,r,s,_,f,_⟩
  · exact .inl b
  letI := order ac
  refine .inr ⟨Q,i,p,h,r,s,f,?_⟩
  intro m L bud x t l small e
  exact (joint_edge bud l e).mp (lt_of_lt_of_eq ((Ordinal.typein_lt_typein _).mpr small) r)
end R5KFairCutTrace
