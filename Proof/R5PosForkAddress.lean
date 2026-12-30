import R5PosForkControl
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
open OrdinalBridge.TbmsLower.Beyond (triad triadBrick cap cap_rank triad_rank gammaLimit enumerator)
open IBLP.Shift.TR (latch)

def bridge (A : Diagram) := latch A (triad A)
def roof (A : Diagram) := cap A triadBrick

theorem roof_eq (A : Diagram) : roof A = fork A ++ [⟨2,[0,1,A.length+1,A.length+4],[]⟩] := by
  rw [VerticalGraph.fork_eq,←TbmsLower.Beyond.triad_eq,roof,cap]
  change A ++ triad A ++ [_] = _
  simp [triad,Nat.add_assoc,triadBrick]

theorem bridge_eq (A : Diagram) : bridge A = fork A ++ [⟨1,[A.length+1,A.length+4],[]⟩] := by
  rw [VerticalGraph.fork_eq,←TbmsLower.Beyond.triad_eq,bridge,latch]
  simp [triad,Nat.add_assoc,TR.link]

theorem roof_gap (p : Path D (roof A)) (ne : A ≠ []) : R A < total ↔ R (roof A) < total := by
  rw [roof,cap_rank (List.length_pos_iff.mpr ne) p]
  exact ⟨Fork.next_strict globalWO,fun h => (Order.succ_le_iff.mp (Ordinal.le_nfp _ _)).trans h⟩

theorem bridge_gap (p : Path D (bridge A)) (ne : A ≠ []) : R A < total ↔ R (bridge A) < total := by
  rw [bridge,triad_rank (List.length_pos_iff.mpr ne) p]
  exact ⟨Fork.gamma_limit globalWO,fun h =>
    (Ordinal.le_iSup (fun m : ℕ => gamma^[m] (R A)) 0).trans_lt h⟩

theorem roof_ne (p : Path D (roof A)) (ne : A ≠ []) : R (roof A) ≠ total := by
  intro e
  have a := (Order.succ_le_iff.mp (Ordinal.le_nfp enumerator (Order.succ (R A)))).trans_eq
    ((cap_rank (List.length_pos_iff.mpr ne) p).symm.trans e)
  exact ((roof_gap p ne).mp a).ne e

theorem bridge_ne (p : Path D (bridge A)) (ne : A ≠ []) : R (bridge A) ≠ total := by
  intro e
  have h := p
  rw [bridge_eq] at h
  have s := ((gap (h.trans (Path.append _ _)) ne).mpr
    ((proper_lt (sound030.ofPath h) (List.prefix_append ..) (by simp)).trans_eq
      ((congrArg R (bridge_eq A)).symm.trans e)))
  exact ((bridge_gap p ne).mp s).ne e

def digits (m : ℕ) := route.dropLast ++ List.replicate m 1

theorem partial_route : fromLimit 0 route.dropLast = fork nested ++ [⟨3,[0,1,20,21,22,23],[22]⟩] := by cbv

theorem run_digits (m : ℕ) : fromLimit 0 (digits m) = run op (fork nested ++ [⟨3,[0,1,20,21,22,23],[22]⟩]) (List.replicate m 1) := by
  rw [←partial_route];simp [digits,fromLimit,run,List.foldl_append]

theorem literal_roof : fromLimit 0 (digits 6) = roof nested := by rw [run_digits,roof_eq];cbv

theorem literal_bridge : fromLimit 0 (digits 7) = bridge nested := by rw [run_digits,bridge_eq];cbv

theorem roof_path : Path D (roof nested) := by rw [←literal_roof];exact R5TriLower.via _

theorem bridge_path : Path D (bridge nested) := by rw [←literal_bridge];exact R5TriLower.via _

theorem prices : R (fromLimit 0 (digits 7)) = gammaLimit (R nested) ∧
    R (fromLimit 0 (digits 6)) = Ordinal.nfp enumerator (Order.succ (R nested)) := by
  rw [literal_bridge,literal_roof]
  exact ⟨triad_rank (by decide) bridge_path,cap_rank (by decide) roof_path⟩

theorem bounds : R (fromLimit 0 route) < R (fromLimit 0 (digits 7)) ∧
    R (fromLimit 0 (digits 7)) < R (fromLimit 0 (digits 6)) ∧
    R (fromLimit 0 (digits 6)) < total ∧ R (fromLimit 0 (digits 6)) < R U := by
  rw [literal,literal_bridge,literal_roof]
  exact ⟨(rank_lt_iff VerticalGraph.reached bridge_path).mpr (by decide +kernel),
    (rank_lt_iff bridge_path roof_path).mpr (by decide +kernel),
    (roof_gap roof_path (by decide)).mp ((gamma_base _).trans (address.1.symm.trans_lt address.2.1)),
    (rank_lt_iff roof_path Window.u_path).mpr (by decide +kernel)⟩

#print axioms roof_ne
#print axioms bridge_ne
#print axioms prices
#print axioms bounds
end R5Pos.ForkGraph
