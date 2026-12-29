import OrdinalBridge.Cap.CrossScan

/-! Cofinality of arbitrary choices of one cell per row. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Reach
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section
namespace Cross
open Next.Twin

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def row (i : ℕ) := op (op top 3) (i+2)

theorem row_path (i : ℕ) : Path D (row i) := path_three.next _ ((sound030.ofPath path_three).always _)
theorem cell_path (i j : ℕ) : Path D (grid i j) := by
  rw [←actual];exact (row_path i).next _ ((sound030.ofPath (row_path i)).always _)

theorem row_positive (i : ℕ) : 0 < (active (row i)).pivot := by
  rw [row,format,state,lastLine];exact Nat.zero_lt_succ _

theorem cell_row (i j : ℕ) : R (grid i j) < R (row i) := by
  rw [←actual]
  exact step_lt (sound030.ofPath (row_path i)) ⟨by rw [row,format,state];simp,j+2,rfl⟩

theorem strict (i j : ℕ) : R (grid i j) < R (grid i (j+1)) := by
  have s := sound030.ofPath (cell_path i (j+1))
  rw [grid.eq_def i (j+1),repeat_next _ _ (j+2),←List.append_assoc] at s ⊢
  exact proper_lt s (List.prefix_append _ _) (by simp [grid,unit])

theorem step_across (i j : ℕ) : R (row i) < R (grid (i+1) j) := by
  have s := sound030.ofPath (cell_path (i+1) j)
  have eq : grid (i+1) j = row i ++ [r1 (left (i+1)),r2 (left (i+1)),r3 (left (i+1)),r4 (left (i+1))] ++
      repeatRows (foot (i+1)) (left (i+1)+5) (j+1) := by
    rw [grid,preRows,repeatRows,row,children,blocks_next,←List.append_assoc Next.Twin.first]
    change _ = before i ++ five (left i) ++ _ ++ _
    rw [show left (i+1) = left i+5 by unfold left;omega]
    simp only [List.append_assoc,five,unit,List.cons_append,List.nil_append];rfl
  rw [eq,List.append_assoc] at s ⊢
  exact proper_lt s (List.prefix_append _ _) (by simp)

theorem exact_row (i : ℕ) : R (row i) = ⨆ j : ℕ, R (grid i j) := by
  rw [expand_lim (sound030.ofPath (row_path i)) (row_positive i)]
  simp_rw [row,actual]

theorem exact_three : R (op top 3) = ⨆ i : ℕ, R (row i) :=
  expand_lim (sound030.ofPath path_three) Next.Twin.positive

theorem single_column (pick : ℕ → ℕ) : R (op top 3) = ⨆ i : ℕ, R (grid i (pick i)) := by
  rw [exact_three]
  apply le_antisymm
  · exact Ordinal.iSup_le_iff.mpr (fun i => (step_across i (pick (i+1))).le.trans
      (Ordinal.le_iSup (fun k => R (grid k (pick k))) (i+1)))
  exact Ordinal.iSup_le_iff.mpr (fun i => (cell_row i _).le.trans (Ordinal.le_iSup (fun k => R (row k)) i))

theorem three_iff (pick : ℕ → ℕ) : R (op top 3) < type Before ↔ ∃ n, ∀ i, R (grid i (pick i)) < Tower.rank n := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := Tower.exists_gt (h.trans_eq native_delta)
    exact ⟨n,fun i => (cell_row i _).trans ((Next.three_child _).trans hn)⟩
  rintro ⟨n,h⟩
  rw [single_column pick]
  exact (Ordinal.iSup_le_iff.mpr (fun i => (h i).le)).trans_lt ((Tower.below n).trans_eq native_delta.symm)

theorem two_iff : R (op (op top 3) 2) < type Before ↔ ∃ n, ∀ j, R (grid 0 j) < Tower.rank n := by
  change R (row 0) < _ ↔ _
  constructor
  · intro h
    obtain ⟨n,hn⟩ := Tower.exists_gt (h.trans_eq native_delta)
    exact ⟨n,fun i => (cell_row 0 i).trans hn⟩
  rintro ⟨n,h⟩
  rw [exact_row]
  exact (Ordinal.iSup_le_iff.mpr (fun i => (h i).le)).trans_lt ((Tower.below n).trans_eq native_delta.symm)

#print axioms strict
#print axioms step_across
#print axioms exact_row
#print axioms single_column
#print axioms two_iff
#print axioms three_iff
end Cross
end
end OrdinalBridge.TbmsLower.Higher.Multi.Reach
