import OrdinalBridge.Cap.ResetCost

/-! Identify a literal descendant and the complete marked packets in each branch. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Next
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I S T : Finset X}
  {k q j n t : ℕ} {C : Env X} {V B : Diagram} {ρ : ℕ → ℕ} {m o : Key}

def fork := run op (op top 3) [0,0,1,2,0,1,2,0,0]
def gate := op fork 1

theorem Q_packet : Q = locked four := by rw [Marked.address];rfl

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem fork_eq : fork = Q ++ [⟨2,[0,1,5,9],[]⟩] := by
  rw [fork,next_window,Marked.address];cbv

theorem gate_eq : gate = latch four (resetRows four.length) := by
  rw [gate,fork_eq,Q_packet];cbv

theorem fork_path : Path IBLP.D fork :=
  below_run (top_path.next 3 ((sound030.ofPath top_path).always _)) _

theorem gate_path : Path IBLP.D gate := fork_path.next _ ((sound030.ofPath fork_path).always _)

theorem gate_op (i : ℕ) : op gate (i+2) = series four (resetRows four.length) (i+2) := by
  have p := gate_path
  rw [gate_eq] at p ⊢
  exact full_latch p _

theorem next_packet (l : 0 < V.length) (i : ℕ) :
    series V (resetRows V.length) (i+1) = locked (series V (resetRows V.length) i) := by
  rw [series,locked,tile,series_len]
  apply congrArg (_ ++ ·)
  let f := TR.slide (V.length+1) (resetRows V.length).length i
  have p : f 0 = 0 := if_pos (by omega)
  have r : f 1 = 1 := if_pos (by omega)
  have t (a : ℕ) (h : 0 < a) : f (V.length+a)=V.length+i*(resetRows V.length).length+a := by
    unfold f;rw [TR.slide,if_neg (by omega)];omega
  change (resetRows V.length).map (pushLine f) = _
  simp only [resetRows,cap,closing,List.map_append,List.map_cons,List.map_nil,pushLine,p,r,
    t 1 (by decide),t 2 (by decide),t 3 (by decide),t 4 (by decide)]

theorem gate_rank : R gate = ⨆ i : ℕ, R (series four (resetRows four.length) (i+2)) := by
  rw [expand_lim (sound030.ofPath gate_path) (by rw [gate_eq,latch,lastLine];exact Nat.zero_lt_succ _)]
  simp_rw [gate_op]

theorem gate_strict (i : ℕ) : R (op gate (i+2)) < R (op gate (i+3)) := by
  have p := (sound030.ofPath gate_path).next (i+3)
  rw [gate_op (i+1),next_packet (by decide),locked] at p ⊢
  rw [gate_op]
  exact proper_lt p (List.prefix_append _ _) (by simp [resetRows])

theorem strict_Q : R Q < R (op gate 2) := by
  have p := (sound030.ofPath gate_path).next 2
  rw [gate_op 0,next_packet (by decide) 1,series_one,locked] at p ⊢
  rw [Q_packet,locked]
  exact proper_lt p (List.prefix_append _ _) (by simp [resetRows])

#print axioms gate_eq
#print axioms gate_rank
#print axioms strict_Q
#print axioms gate_strict
end
end OrdinalBridge.TbmsLower.Higher.Multi.Next
