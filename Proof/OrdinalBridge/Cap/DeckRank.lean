import OrdinalBridge.Cap.DeckCells
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.More.Deck
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Nested
open Forest (attach After join_eq tail_step)
open Reach.Cross (Foot)
open scoped Ordinal
noncomputable section
variable {a b u t n c d : ℕ} {V Y Z X : Diagram} {P : Trail} {p : Foot}
open Reach.Cross Next.Twin

theorem run_next (p : Foot) (a k : ℕ) : runDeck p [] a (k+1) =
    runDeck p [] a k ++ strip p (a+3*k) (a+3*k+1) (a+3*k+1) [] := by
  induction k generalizing a with
  | zero => simp [runDeck]
  | succ k ih =>
    rw [runDeck.eq_2 p [] a (k+1),ih,runDeck.eq_2 p [] a k,List.append_assoc,
      show pin (a+1) []+3*k=a+3*(k+1) by simp [pin,span];omega]

theorem along (i j k : ℕ) : R (cell i j k) < R (cell i j (k+1)) := by
  have s := cell_sound i j (k+1)
  rw [cell,run_next _ _ (k+1),←List.append_assoc] at s
  rw [cell.eq_def i j (k+1),run_next _ _ (k+1),←List.append_assoc]
  exact proper_lt s (List.prefix_append ..) (by simp [cell,strip,duo])

theorem cell_lower (i j k : ℕ) : R (grid i j) < R (cell i (j+2) k) := base_cell _ _ _

theorem cell_upper (i j k : ℕ) : R (cell i (j+2) k) < R (grid i (j+1)) :=
  (cell_stop _ _ _).trans (stop_next _ _)

theorem cofinal (i : ℕ) (pick : ℕ → ℕ) : R (row i) = ⨆ j, R (cell i (j+2) (pick j)) := by
  rw [exact_row]
  apply le_antisymm
  · exact Ordinal.iSup_le_iff.mpr fun j => (cell_lower _ _ _).le.trans
      (Ordinal.le_iSup (fun j => R (cell i (j+2) (pick j))) j)
  exact Ordinal.iSup_le_iff.mpr fun j => (cell_upper _ _ _).le.trans
    (Ordinal.le_iSup (fun j => R (grid i j)) (j+1))

theorem diagonal (pick count : ℕ → ℕ) : R (op Marked.top 3) = ⨆ i, R (cell i (pick i+2) (count i)) := by
  apply le_antisymm
  · rw [single_column pick]
    exact Ordinal.iSup_le_iff.mpr fun i => (cell_lower i (pick i) (count i)).le.trans
      (Ordinal.le_iSup (fun j => R (cell j (pick j+2) (count j))) i)
  rw [single_column (fun i => pick i + 1)]
  exact Ordinal.iSup_le_iff.mpr fun i => (cell_upper i (pick i) (count i)).le.trans
    (Ordinal.le_iSup (fun j => R (grid j (pick j + 1))) i)

theorem two_iff (pick : ℕ → ℕ) : R (op (op Marked.top 3) 2) < type Before ↔
    ∃ n, ∀ j, R (cell 0 (j+2) (pick j)) < Tower.rank n := by
  change R (row 0) < _ ↔ _
  constructor
  · intro h
    obtain ⟨n,hn⟩ := Tower.exists_gt (h.trans_eq native_delta)
    exact ⟨n,fun j => (cell_upper 0 j _).trans ((cell_row 0 _).trans hn)⟩
  rintro ⟨n,h⟩
  rw [cofinal 0 pick]
  exact (Ordinal.iSup_le_iff.mpr (fun i => (h i).le)).trans_lt ((Tower.below n).trans_eq native_delta.symm)

theorem three_iff (pick count : ℕ → ℕ) : R (op Marked.top 3) < type Before ↔
    ∃ n, ∀ i, R (cell i (pick i+2) (count i)) < Tower.rank n := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := Tower.exists_gt (h.trans_eq native_delta)
    exact ⟨n,fun i => (cell_upper i _ _).trans ((cell_row i _).trans ((Next.three_child _).trans hn))⟩
  rintro ⟨n,h⟩
  rw [diagonal pick count]
  exact (Ordinal.iSup_le_iff.mpr (fun i => (h i).le)).trans_lt ((Tower.below n).trans_eq native_delta.symm)

#print axioms along
#print axioms cofinal
#print axioms diagonal
#print axioms two_iff
#print axioms three_iff
end
end OrdinalBridge.TbmsLower.Higher.Multi.More.Deck
