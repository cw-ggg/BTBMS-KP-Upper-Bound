import OrdinalBridge.Cap.Upper

/-! Combine the verified original-address comparisons. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Next
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem comparison : R Q < R (op gate 2) ∧
    (∀ i, R (op gate (i+2)) < R (op gate (i+3)) ∧ R (op gate (i+3)) < R gate) ∧
    R gate < R fork ∧ R fork < R base ∧ R base < R (op head 1) ∧ R (op head 1) < R (op inner 2) ∧
    (∀ i, R (op inner (i+2)) < R (op inner (i+3)) ∧ R (op inner (i+3)) < R inner) ∧
    R inner < type Before :=
  ⟨strict_Q,fun i => ⟨gate_strict i,gate_child _⟩,gate_fork,fork_base,base_one,one_two,
    fun i => ⟨inner_strict i,inner_child _⟩,inner_lt⟩

theorem inner_above : R Q < R inner :=
  strict_Q.trans ((gate_child 2).trans (gate_fork.trans (fork_base.trans (base_one.trans (one_two.trans (inner_child 2))))))

theorem inner_three : R inner < R (op (op top 3) 2) := by
  have q := (sound030.ofPath Twin.path_three).next 2
  have s := (sound030.ofPath Twin.path_three).next 0
  have p : Path (op (op top 3) 0) inner := s.paths.mp ⟨[0,1,2,0,1,2,2,0,0],rfl⟩
  have le : R inner ≤ R (op (op top 3) 0) := by
    rcases pathCases p with e|d
    · exact (congrArg R e.symm).le
    exact (des_lt s d).le
  refine le.trans_lt ?_
  rw [Twin.children 0] at q ⊢
  rw [show op (op top 3) 0=Twin.first by rw [next_window,Twin.first,Marked.address];cbv]
  exact proper_lt q (List.prefix_append _ _) (by simp [Twin.blocks,Twin.five])

theorem three_child (n : ℕ) : R (op (op top 3) n) < R (op top 3) :=
  step_lt (sound030.ofPath Twin.path_three) ⟨by rw [next_window];simp,n,rfl⟩

theorem higher : R inner < R (op (op top 3) 2) ∧
    (∀ i, R (op (op top 3) (i+2)) < R (op (op top 3) (i+3)) ∧ R (op (op top 3) (i+3)) < R (op top 3)) ∧
    (∀ i, R (op top (i+2)) < R (op top (i+3)) ∧ R (op top (i+3)) < R top) :=
  ⟨inner_three,fun i => ⟨Twin.strict_three i,three_child _⟩,fun i => ⟨Upper.strict i,Upper.child _⟩⟩

theorem literal_inner :
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2]) < R (fromLimit 0 [2,1,1,1,1,1,1,1,2,3,0,0,1,2,0,1,2,2,0,0]) ∧
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,3,0,0,1,2,0,1,2,2,0,0]) < type Before ∧
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,3,0,0,1,2,0,1,2,2,0,0]) < R (fromLimit 0 [2,1,1,1,1,1,1,1,2,3,2]) :=
  ⟨inner_above,inner_lt,inner_three⟩

#print axioms comparison
#print axioms higher
#print axioms literal_inner
end
end OrdinalBridge.TbmsLower.Higher.Multi.Next
