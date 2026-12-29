import OrdinalBridge.Cap.CapWindow

/-! One finite tower stage for the second star and all reachable Build diagrams. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Next
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section
set_option maxRecDepth 16384

theorem static_inner {Y : Type} {R' : Y → Y → Prop} [IsWellOrder Y R'] {L : ℕ → ℕ → Prop}
    [IsWellOrder ℕ L] (W : Static L R') (ha : ω+ω+(R four+1)+1 < type L) : R inner ≤ typein R' W.E := by
  rw [inner_rank]
  refine Ordinal.iSup_le_iff.mpr fun n => ?_
  have p := inner_path.next (n+2) ((sound030.ofPath inner_path).always _)
  rw [inner_op] at p
  exact static_built W ha (build_ladder base_build len_base (n+2)) p

theorem common_stage : ∃ N, R inner < Tower.rank (N+1) ∧
    ∀ {V}, Built V → Path IBLP.D V → R V < Tower.rank (N+1) := by
  have l : R four < type Before := YNext.one.trans_lt strict_bounds.1
  have o := one_lt_omega0.trans Tower.omega_lt
  have h := delta_add (delta_add (delta_add Tower.omega_lt Tower.omega_lt) (delta_add (l.trans_eq native_delta) o)) o
  obtain ⟨n,hn⟩ := Tower.exists_gt h
  letI : IsWellOrder ℕ (Fair.Lt (Tower.rel n)) := Tower.wo (n+1)
  exact ⟨n,(static_inner (Fair.witness (Tower.rel n)) hn).trans_lt (typein_lt_type _ _),
    fun b p => (static_built (Fair.witness (Tower.rel n)) hn b p).trans_lt (typein_lt_type _ _)⟩

theorem inner_lt : R inner < type Before := by
  obtain ⟨n,h,_⟩ := common_stage
  exact (h.trans (Tower.below _)).trans_eq native_delta.symm

theorem gate_fork : R gate < R fork := by
  exact step_lt (sound030.ofPath fork_path) ⟨by rw [fork_eq]; simp,1,rfl⟩

theorem fork_base : R fork < R base := by
  have p := sound030.ofPath base_path
  rw [base_eq] at p ⊢
  exact proper_lt p (List.prefix_append _ _) (by simp)

theorem base_one : R base < R (op head 1) := by
  have p := (sound030.ofPath head_path).next 1
  have eq : op head 1 = base ++ [low 9] := by rw [head_eq,base_eq,fork_eq,Marked.address];cbv
  rw [eq] at p ⊢
  exact proper_lt p (List.prefix_append _ _) (by simp)

theorem one_two : R (op head 1) < R (op inner 2) := by
  have p := (sound030.ofPath inner_path).next 2
  have eq : op head 1 = base ++ [low 9] := by rw [head_eq,base_eq,fork_eq,Marked.address];cbv
  rw [inner_op 0] at p ⊢
  rw [eq]
  apply proper_lt p
  · exact ⟨[arc 9,Marked.high 9] ++ tri 12,by simp [ladder,tri]⟩
  simp [ladder,tri]

theorem inner_child (n : ℕ) : R (op inner n) < R inner := by
  exact step_lt (sound030.ofPath inner_path) ⟨by rw [inner_eq,Marked.start]; simp,n,rfl⟩

theorem gate_child (n : ℕ) : R (op gate n) < R gate := by
  exact step_lt (sound030.ofPath gate_path) ⟨by rw [gate_eq,latch]; simp,n,rfl⟩

#print axioms static_inner
#print axioms common_stage
#print axioms inner_lt
#print axioms base_one
#print axioms one_two
end
end OrdinalBridge.TbmsLower.Higher.Multi.Next
