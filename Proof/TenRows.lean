import Harvest

/-! Ten-row literal addresses with common nine-row prefix More.branch. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Further
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open More (branch)
open scoped Ordinal
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

def upper := run op (op top 3) [0,0,1,2,1,2,1,2,1]
def middle := op upper 1
def lower := op middle 1

theorem upper_path : Path IBLP.D upper := below_run Next.Twin.path_three _
theorem middle_path : Path IBLP.D middle := upper_path.next _ ((sound030.ofPath upper_path).always _)
theorem lower_path : Path IBLP.D lower := middle_path.next _ ((sound030.ofPath middle_path).always _)

theorem branch_eq : More.branch = sprout four := by rw [More.branch_eq,More.unit_Q,Next.Q_packet];rfl

theorem upper_eq : upper = sprout four ++ [TR.link 6 10] := by
  rw [upper,next_window,Marked.address];cbv

theorem middle_eq : middle = sprout four ++ [⟨2,[0,1,5,10],[]⟩] := by
  rw [middle,upper_eq];cbv

theorem lower_eq : lower = latch four (slab four.length) := by rw [lower,middle_eq];cbv

theorem middle_run : Run four ⟨5,[]⟩ 10 middle := by
  rw [middle_eq]
  exact Run.start.next (.inl (.pair _ _ (by decide)))

theorem four_path : Path IBLP.D four := by
  have p := More.branch_path
  rw [branch_eq,sprout] at p;exact p.trans (Path.append _ _)

theorem middle_harvest : Harvest (R four) middle :=
  .grow (.seed four_path le_rfl) (by decide) middle_run middle_path

theorem middle_stage : ∃ n, ∃ β < Tower.rank (n+1), R middle ≤ β ∧ ∀ V, Harvest (R four) V → R V ≤ β := by
  obtain ⟨n,β,l,h⟩ := uniform (YNext.one.trans_lt strict_bounds.1)
  exact ⟨n,β,l,h _ middle_harvest,h⟩

theorem middle_lt : R middle < type Before := middle_harvest.lt (YNext.one.trans_lt strict_bounds.1)

theorem lower_middle : R lower < R middle :=
  step_lt (sound030.ofPath middle_path) ⟨by rw [middle_eq];simp,1,rfl⟩

theorem middle_upper : R middle < R upper :=
  step_lt (sound030.ofPath upper_path) ⟨by rw [upper_eq];simp,1,rfl⟩

theorem upper_first : R upper < R Next.Twin.first := by
  have q := (sound030.ofPath Next.Twin.path_three).next 0
  have p : Path (op (op top 3) 0) upper := q.paths.mp ⟨[0,1,2,1,2,1,2,1],rfl⟩
  have e : op (op top 3) 0 = Next.Twin.first := by rw [next_window,Next.Twin.first,Marked.address];cbv
  rw [e] at q p
  exact des_lt q ((pathCases p).resolve_left (by rw [upper_eq,Next.Twin.first,Marked.address];decide))

theorem branch_lower : R More.branch < R lower := by
  have p := lower_path
  rw [lower_eq,latch] at p ⊢
  rw [branch_eq,sprout]
  exact proper_lt (sound030.ofPath p) (List.prefix_append _ _) (by simp)

#print axioms upper_eq
#print axioms middle_eq
#print axioms lower_eq
#print axioms middle_run
#print axioms middle_stage
#print axioms middle_lt
#print axioms lower_middle
#print axioms middle_upper
#print axioms upper_first
#print axioms branch_lower
end
end OrdinalBridge.TbmsLower.Higher.Multi.Further
