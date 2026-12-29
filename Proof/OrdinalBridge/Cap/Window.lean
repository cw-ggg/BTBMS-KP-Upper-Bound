import OrdinalBridge.Cap.Crown

/-! Strict inequalities and a common finite tower stage at the original addresses. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Nested
open IBLP IBLP.WF030 IBLP.Shift Ordinal TBMS.PTO Marked Forest
noncomputable section
set_option maxRecDepth 16384

theorem Q_child (n : ℕ) : R (op Q n) < R Q :=
  step_lt (sound030.ofPath path) ⟨by rw [address];simp,n,rfl⟩

theorem two_lt : R (op Q 2) < type Before := (Q_child 2).trans Q_lt

theorem literal_two :
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1]) < R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,2]) ∧
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,2]) < type Before := ⟨Marked.lower,two_lt⟩

theorem uniform_Q : ∃ n, (∀ j : ℕ, R (op Q j) < R Q) ∧
    R Q < Tower.rank (n+1) ∧ Tower.rank (n+1) < type Before := by
  obtain ⟨n,h⟩ := Q_stage
  exact ⟨n,Q_child,h,(Tower.below _).trans_eq native_delta.symm⟩

theorem literal_window :
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1]) < R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1]) ∧
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1]) < R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,2]) ∧
    (∀ n : ℕ, R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,n+2]) < R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,n+3]) ∧
      R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,n+3]) < R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2])) ∧
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2]) < type Before ∧
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2]) < R (fromLimit 0 [2,1,1,1,1,1,1,1,2,3]) ∧
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,3]) < R (fromLimit 0 [2,1,1,1,1,1,1,1,2]) :=
  ⟨parent_child 1,Marked.lower,fun n => ⟨Marked.strict n,Q_child _⟩,Q_lt,Marked.next_strict⟩

#print axioms Q_child
#print axioms literal_two
#print axioms uniform_Q
#print axioms literal_window
end
end OrdinalBridge.TbmsLower.Higher.Multi.Nested
