import R5KFairSelectAdaptive

/-! The failed strict comparison entails coherent failures on every minimal stock. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairSelect
open R5KFairEscape R5KFairSimultaneous R5KFairAudit R5KFairCompile R5KLogic R5KLowerGap
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic Function
open R5KLowerRestart.FairRun (X)
open R5KWorlds
open R5KLowerRestart.FairRun (graph)
open scoped Classical
variable {F : Set Formula} {B : Body} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {w u v : World} {i L q m n : ℕ} {f g : X → X} {d : Tree F false true [goal Q]}
  {T : Finset (Task F Q)}
open R5KLowerRestart.FairRun (order fits)
open GapStudy.Separation OmegaY.PTO.Gap.Thin

theorem strict (ac : Acc BTBMS.Std.lt tip) (a : ∀ (Q : Declared.Order) (F : Set Formula),
    Essential Q F → Adaptive (order ac) Q F) : Bare.pto Schema.KNamed < rho ac := by
  letI := order ac
  exact (Graph.common (adaptive_compile a)).trans_lt
    ((Ordinal.typein_lt_type _ graph.a).trans_le (fits ac))

structure Obstacle (o : OrderD) (Q : Declared.Order) (i : ℕ) (F : Set Formula) : Prop where
  no : ¬Adaptive o Q F
  all : ∀ d : Tree F false true [goal Q], ¬Select o Q d
  labels : ∃ addr : Task F Q → Site, Coherent o Q i addr ∧
    ∀ d : Tree F false true [goal Q], Laws Q o d addr ∧
      ∀ M (T : Finset (Task F Q)), ∃ x, Trial o Q i M x ∧ Four d o i x.1 x.2.2 addr ∧
        ∀ t ∈ T, Fits x.2.1 t ∧ marked t o (rank Q) i x.1 x.2.1 x.2.2 (addr t)

theorem obstacle (h : Inc o graph.a ≤ rank Q i) (e : Essential Q F) : Obstacle o Q i F := by
  have no : ¬ Ceiling o Q := by
    intro c
    obtain ⟨k,t⟩ := c
    obtain ⟨p,v,l,sm,r⟩ := graph.pair (bank 5 (k+9))
    letI := o
    have high : Inc o v < rank Q i := lt_of_lt_of_le ((Ordinal.typein_lt_typein _).mpr sm) h
    obtain ⟨w,a⟩ := launch le_rfl l r high
    have fee := paid a
    obtain ⟨_,_,_,_,_,_,_,z⟩ := a
    exact t _ _ w (z emptyB).2.lose fee (z emptyB).2.num (z emptyB).2.bad
  obtain ⟨addr,u⟩ := coherent F h
  exact ⟨fun a => no (adaptive_bound a),fun d j => no ((select_iff d).mp j),
    addr,u,fun d => ⟨u.laws e d,u.four d⟩⟩

theorem spectrum (ac : Acc BTBMS.Std.lt tip) : Bare.pto Schema.KNamed < rho ac ∨
    ∃ (Q : Declared.Order) (i : ℕ), Bare.proves Schema.KNamed Q ∧
      Inc (order ac) graph.a < Q.otp ∧ Inc (order ac) graph.a = rank Q i ∧
      ¬graph.Script (order ac) Q ∧ Runs (order ac) Q i ∧ (∃ F, Essential Q F) ∧
      ∀ F, Essential Q F → Obstacle (order ac) Q i F := by
  rcases R5KFairEscape.spectrum ac with c|⟨Q,i,F,p,l,e,s,a,r,_⟩
  · exact .inl c
  exact .inr ⟨Q,i,p,l,e,s,r,⟨F,a⟩,fun _ j => obstacle e.le j⟩

#print axioms R5KFairEscape.packed
#print axioms R5KFairParameters.Conflict.source_forces_test
#print axioms R5KFairParameters.Conflict.paid_exit
#print axioms R5KFairParameters.paid_exit
#print axioms R5KFairRegular.locate
#print axioms R5KFairRegular.analyse
#print axioms exact_edge
#print axioms select_iff
#print axioms adapt
#print axioms strict
#print axioms spectrum
end R5KFairSelect
