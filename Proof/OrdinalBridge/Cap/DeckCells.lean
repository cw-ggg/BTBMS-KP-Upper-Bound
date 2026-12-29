import OrdinalBridge.Cap.DeckClean

/-! A cofinal family for each actual row, ending in adjacent-pair copies of the four-point header. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.More.Deck
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Nested
open Forest (attach After join_eq tail_step)
open Reach.Cross (Foot)
open scoped Ordinal
noncomputable section
variable {a b u t n c d : ℕ} {V Y Z X : Diagram} {P : Trail} {p : Foot}
open Reach.Cross Next.Twin

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def base (i j : ℕ) := preRows i ++ repeatRows (foot i) (left i) j
def atCol (i j : ℕ) := left i + 5*j

def stop (i j : ℕ) := base i j ++ packet (foot i) (atCol i j) (atCol i j+2) (atCol i j+2) [[]]

def cell (i j k : ℕ) := base i j ++ strip (foot i) (atCol i j) (atCol i j+2) (atCol i j+2) [] ++
    runDeck (foot i) [] (atCol i j+4) (k+1)

theorem base_next (i j : ℕ) : base i (j+1) = stop i j ++ [r4 (atCol i j)] := by
  rw [base,repeat_next,stop,base,List.append_assoc,List.append_assoc];rfl

theorem base_ok (i j : ℕ) : Reach.Cross.Fits (foot i) (atCol i j) ∧ (base i j).length = atCol i j+2 ∧
    (IBLP.line (base i j) (foot i).d).father ≤ (foot i).h := by
  obtain ⟨g,l,h⟩ := ok i
  have e : (base i j).length = atCol i j+2 := by
    induction j with
    | zero => simp [base,repeatRows,l,atCol]
    | succ j ih =>
      rw [base,repeat_next,←List.append_assoc,List.length_append,show (Reach.Cross.unit (foot i) (left i+5*j)).length=5 by rfl]
      unfold base at ih;unfold atCol at *;omega
  unfold Reach.Cross.Fits at g
  refine ⟨by unfold Reach.Cross.Fits atCol;omega,e,?_⟩
  rw [base,lineInitial (List.prefix_append ..) (by omega) (by omega)];exact h

theorem base_path (i j : ℕ) : Path IBLP.D (base i j) := by
  have p : Path IBLP.D (base i (j+2)) := cell_path i j
  rw [base_next,stop,base_next i j,stop] at p
  exact (((p.trans (Path.append _ _)).trans (Path.append _ _)).trans (Path.append _ _)).trans (Path.append _ _)

theorem stop_path (i j : ℕ) : Path IBLP.D (stop i j) := by
  have p := base_path i (j+1)
  rw [base_next] at p;exact p.trans (Path.append _ _)

theorem stop_op (i j k : ℕ) : op (stop i j) (k+2) = cell i j k := by
  obtain ⟨g,l,h⟩ := base_ok i j
  exact packet_op g h l (by omega) le_rfl (by simp [ValidTail]) (stop_path i j) k

theorem cell_sound (i j k : ℕ) : Sound (cell i j k) := by
  rw [←stop_op];exact (sound030.ofPath (stop_path i j)).next _

theorem stop_rank (i j : ℕ) : R (stop i j) = ⨆ k, R (cell i j k) := by
  rw [expand_lim (sound030.ofPath (stop_path i j)) (by rw [stop,packet_empty,←List.append_assoc,lastLine];exact Nat.zero_lt_succ _)]
  simp_rw [stop_op]

theorem cell_stop (i j k : ℕ) : R (cell i j k) < R (stop i j) := by
  rw [←stop_op]
  exact step_lt (sound030.ofPath (stop_path i j)) ⟨by simp [stop,packet_empty],_,rfl⟩

theorem stop_next (i j : ℕ) : R (stop i j) < R (base i (j+1)) := by
  have s := sound030.ofPath (base_path i (j+1))
  rw [base_next] at s ⊢
  exact proper_lt s (List.prefix_append ..) (by simp)

theorem base_cell (i j k : ℕ) : R (base i j) < R (cell i j k) := by
  have s := cell_sound i j k
  rw [cell,List.append_assoc] at s ⊢
  exact proper_lt s (List.prefix_append ..) (by simp [strip,duo])

theorem across (i j k m : ℕ) : R (cell i j k) < R (cell i (j+1) m) :=
  (cell_stop i j k).trans ((stop_next i j).trans (base_cell i (j+1) m))

#print axioms stop_op
#print axioms stop_rank
#print axioms across
end
end OrdinalBridge.TbmsLower.Higher.Multi.More.Deck
