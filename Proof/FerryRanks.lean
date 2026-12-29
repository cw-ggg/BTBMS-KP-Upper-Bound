import FerryGrid

/-! Strict comparisons and arbitrary diagonal selections in the first branch. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Further.Ferry
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open Next.Twin
open scoped Ordinal
noncomputable section

def coord (i j : ℕ) := atRow i + 5*(j+1)
def stemAt (i j : ℕ) := strip i (j+1) ++ [⟨3,[left i,right i,center i,coord i j,coord i j+2],[]⟩]
def leaf (i j k : ℕ) := stemAt i j ++ Reach.core (coord i j) (coord i j+2) (coord i j+2) ++ ladder (coord i j+4) (k+1)

theorem stem_len (i j : ℕ) : (stemAt i j).length=coord i j+2 := by
  rw [stemAt,List.length_append,strip_len];rfl

theorem cell_eq (i j : ℕ) : cell i j = Reach.tagged (stemAt i j) (coord i j) (coord i j+2) := by
  rw [cell,strip_next,Reach.tagged,stem_len,stemAt,List.append_assoc];rfl

theorem cell_op (i j k : ℕ) : op (cell i j) (k+2) = leaf i j k := by
  rw [cell_eq,Reach.unfold_star (by omega) (stem_len i j).ge,stem_len];rfl

theorem leaf_path (i j k : ℕ) : Path IBLP.D (leaf i j k) := by
  rw [←cell_op];exact (cell_path i j).next _ ((sound030.ofPath (cell_path i j)).always _)

theorem leaf_cell (i j k : ℕ) : R (leaf i j k) < R (cell i j) := by
  rw [←cell_op];exact step_lt (sound030.ofPath (cell_path i j)) ⟨by rw [cell_eq,Reach.tagged_eq];simp,_,rfl⟩

theorem cell_rank (i j : ℕ) : R (cell i j) = ⨆ k, R (leaf i j k) := by
  rw [expand_lim (sound030.ofPath (cell_path i j)) (by rw [cell_eq,Reach.tagged_eq,lastLine];exact Nat.zero_lt_succ _)]
  simp_rw [cell_op]

theorem along (i j k : ℕ) : R (leaf i j k) < R (leaf i j (k+1)) := by
  have p := sound030.ofPath (leaf_path i j (k+1))
  rw [leaf,ladder_next _ (k+1),←List.append_assoc] at p
  rw [leaf.eq_def i j (k+1),ladder_next _ (k+1),←List.append_assoc]
  exact proper_lt p (List.prefix_append ..) (by simp [leaf,tri])

theorem across (i j k : ℕ) : R (cell i j) < R (leaf i (j+1) k) := by
  have p := sound030.ofPath (leaf_path i (j+1) k)
  rw [leaf,stemAt,List.append_assoc,List.append_assoc] at p ⊢
  exact proper_lt p (List.prefix_append ..) (by simp [cell])

theorem above (i j k : ℕ) : R (row i) < R (leaf (i+1) j k) := by
  have p := sound030.ofPath (leaf_path (i+1) j k)
  have e : ∃ T, strip (i+1) (j+1) = row i ++ T := by
    change ∃ T, strip (i+1) (j+1) = prior (i+1) ++ T
    rw [prior_eq,strip,ribbon,band]
    rw [List.cons_append]
    refine ⟨Reach.pack (atRow (i+1)) (atRow (i+1)+2) (atRow (i+1)+2) ++
      ribbon (left (i+1)) (right (i+1)) (center (i+1)) (atRow (i+1)+5) j,?_⟩
    rw [List.append_assoc,List.singleton_append]
  obtain ⟨T,e⟩ := e
  rw [leaf,stemAt,e,List.append_assoc,List.append_assoc,List.append_assoc] at p ⊢
  exact proper_lt p (List.prefix_append ..) (by simp)

theorem arbitrary_column (i : ℕ) (pick : ℕ → ℕ) : R (row i) = ⨆ j, R (leaf i j (pick j)) := by
  rw [row_rank]
  apply le_antisymm
  · exact Ordinal.iSup_le_iff.mpr fun j => (across _ _ _).le.trans
      (Ordinal.le_iSup (fun j => R (leaf i j (pick j))) (j+1))
  exact Ordinal.iSup_le_iff.mpr fun j => (leaf_cell _ _ _).le.trans
    (Ordinal.le_iSup (fun j => R (cell i j)) j)

theorem diagonal (pick count : ℕ → ℕ) : R Next.Twin.first = ⨆ i, R (leaf i (pick i) (count i)) := by
  rw [exact_first]
  apply le_antisymm
  · exact Ordinal.iSup_le_iff.mpr fun i => (above _ _ _).le.trans
      (Ordinal.le_iSup (fun i => R (leaf i (pick i) (count i))) (i+1))
  exact Ordinal.iSup_le_iff.mpr fun i => ((leaf_cell _ _ _).trans (cell_row _ _)).le.trans
    (Ordinal.le_iSup (fun i => R (row i)) i)

theorem first_iff (pick count : ℕ → ℕ) : R Next.Twin.first < type Before ↔
    ∃ n, ∀ i, R (leaf i (pick i) (count i)) < Tower.rank n := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := Tower.exists_gt (h.trans_eq native_delta)
    exact ⟨n,fun i => (leaf_cell _ _ _).trans ((cell_row _ _).trans ((below _).trans hn))⟩
  rintro ⟨n,h⟩
  rw [diagonal pick count]
  exact (Ordinal.iSup_le_iff.mpr (fun i => (h i).le)).trans_lt ((Tower.below n).trans_eq native_delta.symm)

theorem original (i j k : ℕ) : op (op (op (op (op top 3) 0) (i+2)) (j+2)) (k+2) = leaf i j k := by
  rw [first_address,actual,row_op,cell_op]

theorem literal (pick count : ℕ → ℕ) :
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,3,0]) =
    ⨆ i, R (fromLimit 0 [2,1,1,1,1,1,1,1,2,3,0,i+2,pick i+2,count i+2]) := by
  have h := diagonal pick count
  simp_rw [←original,←first_address] at h
  exact h

#print axioms cell_op
#print axioms cell_rank
#print axioms along
#print axioms across
#print axioms above
#print axioms arbitrary_column
#print axioms diagonal
#print axioms first_iff
#print axioms original
#print axioms literal
end
end OrdinalBridge.TbmsLower.Higher.Multi.Further.Ferry
