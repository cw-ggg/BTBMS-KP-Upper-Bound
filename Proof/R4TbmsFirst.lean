import R4TbmsRun

/-! Every actual F[i+2] has a derivation with movable packet exits. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R4Tbms
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open Further.Ferry Next.Twin
open scoped Ordinal
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {α : Ordinal.{0}} {m : Key} {c : ℕ} {V : Diagram}

theorem base_run : Run (R four) ((Key.mk 5 []).add 7 9 9) 9 Further.Ferry.base := by
  have r : Run (R four) Nested.blank 0 four := .seed Further.four_path (by decide) le_rfl
  have h : Run (R four) ⟨5,[]⟩ 7 Q := by
    rw [Next.Q_packet];exact r.pack (.global _)
  unfold Further.Ferry.base Reach.Cross.start
  have h' := h.next (.inl (.triple _ _ _ (by decide)))
  rw [show Q.length = 8 by rw [Marked.address];rfl] at h'
  exact h'

theorem add_unit (r : Run α (m.add c (c+2) (c+2)) (c+2) V) (len : V.length = c+2) :
    Run α ((m.add c (c+2) (c+3)).add (c+5) (c+7) (c+7)) (c+7) (V ++ Further.Ferry.unit c) := by
  have t := r.pack (.localAt _ (Sub.refl _))
  rw [len] at t
  have h := t.next (.inr ⟨m,c,c+2,c+3,Sub.refl _,.three _ _ (by omega)⟩)
  rw [List.length_append,len,show (Reach.pack c (c+2) (c+2)).length=4 by rfl,List.append_assoc] at h
  exact h

theorem prior_run (i : ℕ) : ∃ m : Key,
    Run (R four) (m.add (atRow i) (atRow i+2) (atRow i+2)) (atRow i+2) (Further.Ferry.prior i) := by
  induction i with
  | zero => rw [Further.Ferry.prior,repeatRows,List.append_nil];exact ⟨_,base_run⟩
  | succ i ih =>
    obtain ⟨m,h⟩ := ih
    rw [prior_next,show atRow (i+1)=atRow i+5 by unfold atRow;omega]
    exact ⟨_,add_unit h (prior_len _)⟩

theorem row_built (i : ℕ) : Built (R four) (row i) := by
  obtain ⟨m,h⟩ := prior_run (i+1)
  exact ⟨row_path i,_,_,h⟩

/-- A bound on the exceptional terminals pays every row and therefore the whole
    three-index family with *one* endpoint strictly inside a finite tower. -/
theorem first_uniform (ha : α < type Before) (g : Fence (R Next.Twin.first) α) :
    ∃ n, ∃ γ < Tower.rank (n+1), R Next.Twin.first ≤ γ ∧
      ∀ i j k, R (leaf i j k) < R (Further.Ferry.cell i j) ∧ R (Further.Ferry.cell i j) < R (row i) ∧ R (row i) ≤ γ := by
  obtain ⟨n,γ,l,h⟩ := uniform (YNext.one.trans_lt strict_bounds.1) ha g
  have u (i) := h _ (row_built i) (below i)
  exact ⟨n,γ,l,by rw [exact_first];exact Ordinal.iSup_le_iff.mpr u,
    fun _ _ _ => ⟨leaf_cell ..,cell_row ..,u _⟩⟩

theorem first_iff_gate : R Next.Twin.first < type Before ↔ ∃ α < type Before, Fence (R Next.Twin.first) α := by
  constructor
  · exact fun h => ⟨_,h,fun _ _ l _ => l.le⟩
  rintro ⟨_,ha,g⟩
  obtain ⟨n,_,l,h,_⟩ := first_uniform ha g
  exact ((h.trans_lt l).trans (Tower.below _)).trans_eq native_delta.symm

#print axioms base_run
#print axioms add_unit
#print axioms prior_run
#print axioms row_built
#print axioms gate_of_exit
#print axioms first_uniform
#print axioms first_iff_gate
end
end OrdinalBridge.TbmsLower.Higher.Multi.R4Tbms
