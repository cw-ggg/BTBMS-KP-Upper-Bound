import R5PosForkBound
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 25000000
noncomputable section
namespace R5Pos.ForkGraph
open IBLP IBLP.WF030 IBLP.Shift OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open R5Pos.Graph (total)
open R5TRExtraComplete (globalWO)
open scoped Ordinal
open R5Pos.DiagGraph (fork literal)
open R5Pos.IterGraph (route)
open OrdinalBridge.TbmsLower.Beyond (gamma gamma_base)
variable {X A : Diagram}

theorem gap (p : Path D (fork A)) (ne : A ≠ []) : R A < total ↔ R (fork A) < total := by
  rw [VerticalGraph.price p ne]
  exact ⟨Fork.strict globalWO,fun l => (gamma_base _).trans l⟩

theorem unequal (p : Path D (fork A)) (ne : A ≠ []) : R (fork A) ≠ total := by
  intro e
  have l := (VerticalGraph.gap p ne).mpr e.le
  exact ((gap p ne).mp l).ne e

theorem no_turn (q : Path D X) (hi : total ≤ R X) {n : ℕ} (t : R5TriDepth.turn X n)
    (pos : 0 < n) (p : Path D (fork A)) (ne : A ≠ []) (h : A <+: X.dropLast) :
    R (fork A) < R X := by
  by_contra! b
  obtain ⟨f,e⟩ := VerticalGraph.turn q hi t pos p ne h b
  exact unequal p ne ((congrArg R f).symm.trans e)

theorem address : R (fromLimit 0 route) = gamma (R nested) ∧
    R (fromLimit 0 route) < total ∧ R (fromLimit 0 route) < R U := by
  rw [literal]
  obtain ⟨e,l,h⟩ := VerticalGraph.low
  exact ⟨e,l.lt_of_ne (unequal VerticalGraph.reached (by decide)),h⟩

theorem series : (⨆ n, R (fromLimit 0 (VerticalGraph.digits n))) = R (fromLimit 0 route) ∧
    (⨆ n, R (fromLimit 0 (VerticalGraph.digits n))) < total :=
  ⟨VerticalGraph.series.2.trans address.1.symm,VerticalGraph.series.2.trans_lt
    (address.1.symm.trans_lt address.2.1)⟩

#print axioms gap
#print axioms no_turn
#print axioms address
#print axioms series
end R5Pos.ForkGraph
