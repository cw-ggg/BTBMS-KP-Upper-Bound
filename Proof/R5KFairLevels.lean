import R5KFairLevelsSource

/-! Read the interval on the original graph. A failure of the whole strict
comparison would leave cofinally many actual large sources with paid exits. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairLevels
open R5KLowerGap R5KLowerRestart.FairRun R5KLogic Ordinal
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin GapStudy.Separation
open OneY.PairPTO.ACA.Second R4Logic
open R5KFairCompile (OrderD Levels Atomic analyse width castNext)

theorem read {o : OrderD} {Q : Declared.Order} (h : graph.Script o Q) :
    Q.otp ≤ Graph.pos o graph.a := by
  letI := o
  obtain ⟨_,A,r,n,k,c,p⟩ := h
  obtain ⟨x,v,l,m,e⟩ := graph.pair n
  have inc : StrictMono (Graph.pos o) := fun _ _ t => (typein_lt_typein _).mpr t
  exact (Arena.read r inc c (p x v l e)).trans (Order.succ_le_iff.mpr (inc m))

theorem limitBound : Order.IsSuccLimit bound := by
  apply isSuccLimit_opow one_lt_omega0
  rw [degree,castNext 4,opow_succ]
  exact isSuccLimit_mul_right (opow_pos _ omega0_pos) isSuccLimit_omega0

/-- An inhabited extension of the class, without an ordinal parameter. -/
theorem exampleSource :
    ∃ (Q : Declared.Order) (F : Set Formula) (d : Tree F false true [goal Q]) (m : ℕ),
      Q.otp = Order.succ (omega0 ^ omega0) ∧ Bare.proves Schema.KNamed Q ∧
      F.Finite ∧ F ⊆ Source.theory ∧ 2 ≤ m ∧ d.height+1 < m ∧ d.cuts < m ∧
      (∀ n, ¬Levels Q n (fun _ => True)) ∧ ∀ o : OrderD, graph.Script o Q :=
  sourceInterval (Order.lt_succ _) (limitBound.succ_lt higher)

/-- The new type cutoff is still below an actual K-provable order. -/
theorem larger : ∃ Q : Declared.Order, Bare.proves Schema.KNamed Q ∧ bound < Q.otp := by
  obtain ⟨P,pr,l⟩ := host
  exact ⟨_,Schema.global_to_K (k := 1) (Bare.lift_proof pr),l.trans_le (Declared.full_le P)⟩

theorem common (o : OrderD) : bound ≤ Graph.pos o graph.a := by
  apply le_of_not_gt
  intro l
  have s := limitBound.succ_lt l
  obtain ⟨Q,e,_⟩ := sourceOfType s.le
  exact (Order.lt_succ _).not_ge (e.symm.trans_le (read (script o (e.trans_lt s))))

theorem localBound (ac : Acc BTBMS.Std.lt tip) : bound < rho ac := by
  letI := order ac
  exact (common (order ac)).trans_lt ((typein_lt_type _ graph.a).trans_le (fits ac))

theorem ordinary (o : IsWellOrder BTBMS.Std BTBMS.Std.lt) :
    letI := o
    bound < typein BTBMS.Std.lt tip ∧ typein BTBMS.Std.lt tip < typein BTBMS.Std.lt fourth ∧
    typein BTBMS.Std.lt fourth < type BTBMS.Std.lt := by
  letI := o
  exact ⟨(localBound (o.wf.apply tip)).trans_eq (rank_eq o),
    (typein_lt_typein _).mpr star_lt,typein_lt_type _ fourth⟩

theorem frontier (ac : Acc BTBMS.Std.lt tip) : Bare.pto Schema.KNamed < rho ac ∨
    ∀ α < Bare.pto Schema.KNamed,
    ∃ (Q : Declared.Order) (F : Set Formula) (d : Tree F false true [goal Q]) (m : ℕ),
      Bare.proves Schema.KNamed Q ∧ F.Finite ∧ F ⊆ Source.theory ∧ 2 ≤ m ∧
      d.height+1 < m ∧ d.cuts < m ∧ α < Q.otp ∧ bound < Q.otp ∧
      ¬graph.Script (order ac) Q ∧ (∀ n, ¬Levels Q n (fun _ => True)) ∧
      ∀ (B : R5KFairCompile.Body) (M : ℕ), ∃ L ≥ M, Atomic B (order ac) Q F L := by
  by_cases h : Bare.pto Schema.KNamed < rho ac
  · exact .inl h
  right
  intro α lt
  letI := order ac
  have low : Graph.pos (order ac) graph.a < Bare.pto Schema.KNamed :=
    ((typein_lt_type _ graph.a).trans_le (fits ac)).trans_le (not_lt.mp h)
  obtain ⟨Q,pr,z⟩ : ∃ Q, Bare.proves Schema.KNamed Q ∧
      max α (Graph.pos (order ac) graph.a) < Q.otp := by
    by_contra! no
    exact (max_lt lt low).not_ge (Bare.pto_le no)
  obtain ⟨a,b⟩ := max_lt_iff.mp z
  have no : ¬graph.Script (order ac) Q := fun sc => b.not_ge (read sc)
  obtain ⟨F,d,m,fin,sub,t,ht,cuts⟩ := finite_budget (root_of_proof Q pr)
  refine ⟨Q,F,d,m,pr,fin,sub,t,ht,cuts,a,(common _).trans_lt b,no,
    fun _ l => no (R5KFairCompile.script _ l),?_⟩
  intro B M
  obtain ⟨L,k,p⟩ := (analyse B (order ac) d fin (m := m+M) (by omega) (by omega)).resolve_left no
  exact ⟨L,by unfold width at k; omega,p⟩

#print axioms exampleSource
#print axioms larger
#print axioms localBound
#print axioms ordinary
#print axioms frontier
end R5KFairLevels
