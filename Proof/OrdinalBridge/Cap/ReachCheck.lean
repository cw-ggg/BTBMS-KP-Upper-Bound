import OrdinalBridge.Cap.CrossRank

/-! Literal addresses, obstruction to the old band condition and uniform bounds. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Reach
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section

namespace Cross
open Next.Twin

/-- The copied bar really survives, although the ordinary band test fails. -/
theorem outside {p : Foot} {c : ℕ} (g : Fits p c) (X : Diagram) :
    survives X (r5 c) (bar p c) (c+2) = true ∧ ¬ StepUp.RowOK c (r5 c).pivot (bar p c) := by
  refine ⟨bar_kept g X,fun h => ?_⟩
  have q := (h.1 (c+2) (List.mem_singleton_self _)).2
  rw [Line.paired,slot g] at q
  change c+3 ≤ p.b at q
  unfold Fits at g;omega

theorem each_outside (i : ℕ) :
    ∃ r ∈ (row i).drop ((active (row i)).pivot-1),
      ¬ StepUp.RowOK (active (row i)).minPt (active (row i)).pivot r ∧
      ∀ m ∈ r.marks, survives (row i) (active (row i)) r m = true := by
  obtain ⟨g,l,_⟩ := ok i
  rw [row,format,state,lastLine,
    show (r5 (left i)).pivot-1=(preRows i).length by rw [l];rfl,List.append_assoc,List.drop_left]
  refine ⟨bar (foot i) (left i),by simp [unit],(outside g (row i)).2,?_⟩
  intro m hm
  obtain rfl := List.mem_singleton.mp hm
  exact (outside g _).1

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

theorem H_first : R H < R Next.Twin.first := by
  have q := (sound030.ofPath path_three).next 0
  have p : Path (op (op top 3) 0) H := q.paths.mp ⟨[0,1,2,0,1],rfl⟩
  have e : op (op top 3) 0 = Next.Twin.first := by rw [next_window,Next.Twin.first,Marked.address];cbv
  rw [e] at q p
  have ne : Next.Twin.first ≠ H := by
    intro h
    have j := congrArg List.length h
    rw [Next.Twin.first,Marked.address,H_eq] at j
    exact absurd j (by decide)
  exact des_lt q ((pathCases p).resolve_left ne)

theorem first_cell (j : ℕ) : R Next.Twin.first < R (grid 0 j) := by
  have p := sound030.ofPath (cell_path 0 j)
  let Z := [r1 7,r2 7,r3 7,r4 7] ++ repeatRows initial 12 (j+1)
  have e : grid 0 j = Next.Twin.first ++ Z := by
    rw [grid,preRows,start,repeatRows,Next.Twin.first,List.append_assoc,List.append_assoc];rfl
  rw [e] at p ⊢
  exact proper_lt p (List.prefix_append _ _) (by simp [Z])

#print axioms outside
#print axioms each_outside
#print axioms H_first
#print axioms first_cell
end Cross

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem chain : R Next.inner < R (op Next.head 2) ∧ R (op Next.head 2) < R Next.head ∧
    Next.head = op H 2 ∧ (∀ i, R (op H (i+2)) < R (op H (i+3)) ∧ R (op H (i+3)) < R H) ∧
    R H < type Before ∧ R H < R Next.Twin.first ∧
    (∀ j, R Next.Twin.first < R (Cross.grid 0 j)) ∧
    (∀ i j, R (Cross.grid i j) < R (Cross.grid i (j+1)) ∧ R (Cross.grid i (j+1)) < R (Cross.row i) ∧
      R (Cross.row i) < R (Cross.grid (i+1) j)) :=
  ⟨start_chain.1,start_chain.2,rfl,fun i => ⟨H_strict i,H_child _⟩,H_lt,Cross.H_first,Cross.first_cell,
    fun i j => ⟨Cross.strict i j,Cross.cell_row i _,Cross.step_across i j⟩⟩

theorem literal_H :
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,3,0,0,1,2,0,1,2,2,0,0]) < R (fromLimit 0 [2,1,1,1,1,1,1,1,2,3,0,0,1,2,0,1]) ∧
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,3,0,0,1,2,0,1]) < type Before ∧
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,3,0,0,1,2,0,1]) < R (fromLimit 0 [2,1,1,1,1,1,1,1,2,3,2,2]) := by
  have h := Cross.H_first.trans (Cross.first_cell 0)
  rw [←Cross.actual] at h
  exact ⟨I_H,H_lt,h⟩

#print axioms chain
#print axioms literal_H
namespace Branches
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem op_twice (i j : ℕ) : op (op H (i+2)) (j+2) =
    four ++ bare 0 1 4 (i+1) ++ runRows (i+1) (pin 4 (i+1)) (j+1) := by
  rw [H_op,blocks];exact bundle_op rfl (by decide) (by decide) _

theorem append_run (c i j : ℕ) : ∃ D : Diagram, D ≠ [] ∧ runRows i c (j+1)=runRows i c j ++ D := by
  induction j generalizing c with
  | zero =>
    rw [runRows,runRows,runRows,List.append_nil]
    exact ⟨bare c (c+1) (c+1) i,List.length_pos_iff.mp (by rw [bare_len];omega),rfl⟩
  | succ j ih =>
    obtain ⟨D,g,h⟩ := ih (pin (c+1) i)
    exact ⟨D,g,by rw [runRows.eq_2 i c (j+1),h,runRows.eq_2 i c j,List.append_assoc]⟩

theorem strict (i j : ℕ) : R (op (op H (i+2)) (j+2)) < R (op (op H (i+2)) (j+3)) := by
  have p := ((sound030.ofPath H_path).next (i+2)).next (j+3)
  obtain ⟨D,g,h⟩ := append_run (pin 4 (i+1)) (i+1) (j+1)
  rw [op_twice i (j+1),h,←List.append_assoc] at p ⊢
  rw [op_twice i j]
  exact proper_lt p (List.prefix_append _ _) (by simp [g])

theorem child (i j : ℕ) : R (op (op H (i+2)) j) < R (op H (i+2)) := by
  exact step_lt ((sound030.ofPath H_path).next (i+2)) ⟨by rw [H_op,blocks,full];simp,j,rfl⟩

theorem common : ∃ n, (∀ i j, R (op (op H (i+2)) j) < R (op H (i+2)) ∧ R (op H (i+2)) < R H) ∧
    R H < Tower.rank (n+1) ∧ Tower.rank (n+1) < type Before := by
  obtain ⟨n,h⟩ := H_stage
  exact ⟨n,fun i j => ⟨child i j,H_child _⟩,h,(Tower.below _).trans_eq native_delta.symm⟩

#print axioms op_twice
#print axioms strict
#print axioms common
end Branches
end
end OrdinalBridge.TbmsLower.Higher.Multi.Reach
