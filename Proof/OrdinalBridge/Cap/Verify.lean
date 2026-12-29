import OrdinalBridge.Cap.Chain

/-! Strict comparisons on the original iBLP addresses. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi
open IBLP IBLP.WF030 IBLP.Shift Ordinal OneY.PairPTO TBMS.PTO Forest
open scoped Ordinal
noncomputable section

theorem parent_two : op parent 2 = second := by
  rw [parent_op 0,second_address];rfl

theorem parent_child (j : ℕ) : R (op parent j) < R parent :=
  step_lt (sound030.ofPath parent_path) ⟨by rw [parent_address];decide,j,rfl⟩

theorem second_child (j : ℕ) : R (op second j) < R second := by
  rw [second_address];exact step_lt (sound030.ofPath second_path) ⟨by decide,j,rfl⟩

theorem common_stage : ∃ m, (∀ n : ℕ, advance^[n+2] 0 < R second) ∧
    (∀ j : ℕ, R (op parent j) < R parent) ∧ R second < R parent ∧
    R parent < Tower.rank m ∧ Tower.rank m < type Before := by
  obtain ⟨m,h⟩ := parent_stage
  refine ⟨_,fun n => ?_,parent_child,by rw [←parent_two];exact parent_child _,h,
    (Tower.below _).trans_eq native_delta.symm⟩
  rw [←branch_rank];exact second_child _

theorem uniform_stage : ∃ m, ∀ n : ℕ, advance^[n+2] 0 < Tower.rank m := by
  obtain ⟨m,h,g,u,v,_⟩ := common_stage
  exact ⟨m,fun n => ((h n).trans u).trans v⟩

set_option maxRecDepth 16384 in
theorem literal_strict :
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1]) < type Before ∧
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1]) < type Before := ⟨second_lt,parent_lt⟩

set_option maxRecDepth 16384 in
theorem literal_window_strict :
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1,1]) < R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1,2,0,0,0]) ∧
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1,2,0,0,0]) < R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1,2]) ∧
    (∀ n : ℕ, R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1,n+2]) <
       R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1,n+3]) ∧
       R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1,n+3]) < R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1])) ∧
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,1]) < R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,3]) ∧
    (∀ n : ℕ, R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,n+2]) <
       R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,n+3]) ∧
       R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1,n+3]) < R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1])) ∧
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2,1]) < type Before ∧ type Before < R (fromLimit 0 [2,2]) := by
  have u : R second < R (op parent 3) := by rw [←parent_two];exact parent_strict 0
  exact ⟨joined_window.1,joined_window.2.1,fun n => ⟨branch_strict n,second_child _⟩,u,
    fun n => ⟨parent_strict n,parent_child _⟩,parent_lt,Upstream.tbms_window.2⟩

#print axioms second_rank
#print axioms second_lt
#print axioms parent_two
#print axioms parent_stage
#print axioms parent_lt
#print axioms common_stage
#print axioms uniform_stage
#print axioms literal_strict
#print axioms literal_window_strict
end
end OrdinalBridge.TbmsLower.Higher.Multi
