import R5PosClosureFamily
set_option autoImplicit false
noncomputable section
namespace R5Pos.ClosureGraph
open IBLP IBLP.WF030 IBLP.Shift OrdinalBridge
open R5Pos.Graph (total)
open R5TRExtraComplete (globalWO)
open R5Pos.Closure (firstVal first_normal)
open scoped Ordinal
variable {X A : Diagram} {a : Ordinal.{0}}

theorem gap_jump (a : Ordinal.{0}) : jump a < total ↔ a < total :=
  ⟨fun t => (Order.succ_le_iff.mp (Ordinal.le_nfp _ _)).trans t, Closure.first_next globalWO⟩

theorem outside (a : Ordinal.{0}) : total ≤ a ∨ jump a < total :=
  (le_or_gt total a).imp_right (gap_jump a).mpr

theorem attained (h : A = U ∨ A = P) : Path D (top base A) ∧ R (top base A) = jump (R A) ∧
    (R A < total ↔ R (top base A) < total) ∧ R (top base A) ≠ total := by
  have s : Path D (IterGraph.front A) := by
    rcases h with rfl|rfl
    · exact IterGraph.path_front (OrdinalBridge.reachable 33 (by decide)) IterGraph.U_frame 0
    exact IterGraph.path_front (OrdinalBridge.reachable 15 (by decide)) IterGraph.P_frame 0
  have p : Path D (top base A) := by
    rw [←frame h]
    exact below_run (s.next 2 ((sound030.ofPath s).always _)) _
  have v : 0 < A.length := by rcases h with rfl|rfl <;> decide
  refine ⟨p,top_rank v p,top_gap v p,?_⟩
  rw [top_rank v p]
  intro e
  exact e.not_lt ((gap_jump _).mpr ((Order.succ_le_iff.mp (Ordinal.le_nfp _ _)).trans_eq e))

theorem strict_address (e : R X = total) (h : A = U ∨ A = P) :
    R X ≤ R A ∨ R (top base A) < R X := by
  rw [e,(attained h).2.1]
  exact outside _

theorem bounded_family {ι : Type*} [Small.{0} ι] [Nonempty ι] (f : ι → Ordinal.{0}) (a : Ordinal.{0}) :
    Ordinal.derivFamily (Closure.familyD f) a < total ↔
      (∃ d < total, ∀ i, f i < d) ∧ a < total := by
  rw [Closure.enum_lt globalWO]
  constructor
  · rintro ⟨h,l⟩
    exact ⟨⟨_,h,fun i => (Order.lt_succ (f i)).trans_le (Ordinal.le_iSup (fun j => Order.succ (f j)) i)⟩,l⟩
  rintro ⟨⟨d,h,u⟩,l⟩
  exact ⟨(Ordinal.iSup_le (fun i => Order.succ_le_iff.mpr (u i))).trans_lt h,l⟩

#print axioms attained
#print axioms strict_address
#print axioms bounded_family
end R5Pos.ClosureGraph
