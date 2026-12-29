import OrdinalBridge.Cap.DeckRank

/-! All positions in the two chains use the original operator. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.More
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Nested Marked
open scoped Ordinal
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Deck
open Reach.Cross

theorem actual_stop (i j : ℕ) : op (grid i j) 0 = stop i (j+1) := by
  change (base i (j+2)).dropLast = _
  rw [base_next,List.dropLast_concat]

theorem actual_cell (i j k : ℕ) :
    op (op (op (op (op top 3) (i+2)) (j+3)) 0) (k+2) = cell i (j+2) k := by
  rw [Reach.Cross.actual i (j+1),actual_stop,stop_op]

theorem first_header : Next.Twin.first = base 0 0 ++ [header initial 7 9 9] := by
  rw [base,preRows,repeatRows,List.append_nil,Reach.Cross.start,Next.Twin.first,List.append_assoc];rfl

theorem outside {p : Foot} {a b u n : ℕ} (g : Reach.Cross.Fits p a) (ab : a < b) (bu : b ≤ u) (X : Diagram) :
    survives X (cap a b u n) (header p a b u) b = true ∧ ¬ StepUp.RowOK a (u+1) (header p a b u) := by
  refine ⟨kept g ab bu X,fun h => ?_⟩
  have pair := (h.1 b (List.mem_singleton_self _)).2
  unfold Reach.Cross.Fits at g
  simp only [Line.paired,header,List.idxOf_cons_ne _ (show p.a ≠ b by omega),List.idxOf_cons_ne _ (show p.b ≠ b by omega),
    List.idxOf_cons_ne _ (show p.h ≠ b by omega),List.idxOf_cons_ne _ (show p.d ≠ b by omega),
    List.idxOf_cons_ne _ ab.ne,List.idxOf_cons_self] at pair
  change u+1 ≤ p.b at pair;omega

#print axioms actual_cell
#print axioms first_header
#print axioms outside
end Deck

theorem branch_child (n : ℕ) : R (op branch n) < R branch :=
  step_lt (sound030.ofPath branch_path) ⟨by rw [branch_eq];simp [lead],_,rfl⟩

theorem branch_first : R branch < R Next.Twin.first := by
  have q := (sound030.ofPath Next.Twin.path_three).next 0
  have p : Path (op (op top 3) 0) branch := q.paths.mp ⟨[0,1,2,0],rfl⟩
  have e : op (op top 3) 0 = Next.Twin.first := by rw [next_window,Next.Twin.first,Marked.address];cbv
  rw [e] at q p
  exact des_lt q ((pathCases p).resolve_left (by rw [branch_eq,Next.Twin.first,Marked.address];decide))

theorem window : op branch 1 = Reach.H ∧ R Reach.H < R (op branch 2) ∧
    (∀ n, R (op branch (n+2)) < R (op branch (n+3)) ∧ R (op branch (n+3)) < R branch) ∧
    R branch < type Before ∧ R branch < R Next.Twin.first ∧
    (∀ i j k, R (Reach.Cross.grid i j) < R (Deck.cell i (j+2) k) ∧
      R (Deck.cell i (j+2) k) < R (Deck.cell i (j+2) (k+1)) ∧
      R (Deck.cell i (j+2) (k+1)) < R (Reach.Cross.grid i (j+1))) :=
  ⟨rfl,above_H,fun n => ⟨branch_strict n,branch_child _⟩,branch_small,branch_first,
    fun _ _ _ => ⟨Deck.cell_lower ..,Deck.along ..,Deck.cell_upper ..⟩⟩

theorem literal_branch :
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,3,0,0,1,2,0,1]) < R (fromLimit 0 [2,1,1,1,1,1,1,1,2,3,0,0,1,2,0,2]) ∧
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,3,0,0,1,2,0,2]) < R (fromLimit 0 [2,1,1,1,1,1,1,1,2,3,0,0,1,2,0]) ∧
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,3,0,0,1,2,0]) < type Before ∧
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,3,0,0,1,2,0]) < R (fromLimit 0 [2,1,1,1,1,1,1,1,2,3,0]) := by
  have e : op (op top 3) 0 = Next.Twin.first := by rw [next_window,Next.Twin.first,Marked.address];cbv
  have h := branch_first
  rw [←e] at h
  exact ⟨above_H,branch_child _,branch_small,h⟩

theorem literal_two (pick : ℕ → ℕ) :
    R (fromLimit 0 [2,1,1,1,1,1,1,1,2,3,2]) =
    ⨆ j, R (fromLimit 0 [2,1,1,1,1,1,1,1,2,3,2,j+3,0,pick j+2]) := by
  have h := Deck.cofinal 0 pick
  simp_rw [←Deck.actual_cell] at h
  exact h

#print axioms branch_first
#print axioms window
#print axioms literal_branch
#print axioms literal_two
end
end OrdinalBridge.TbmsLower.Higher.Multi.More
