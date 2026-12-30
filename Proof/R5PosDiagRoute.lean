import R5PosDiagFork
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 25000000
noncomputable section
namespace R5Pos.VerticalGraph
open IBLP IBLP.WF030 IBLP.Shift OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open R5Pos.Graph (total)
open R5TRExtraComplete (globalWO)
open IBLP.Shift.TR (latch series mass)
open scoped Ordinal
open OrdinalBridge.TbmsLower (phi phi_normal)
open OrdinalBridge.TbmsLower.Beyond (Valid seat)
open R5Pos.ZetaGraph (gate gate_eq)
variable {X A Y : Diagram} {P₀ : List Diagram}
open R5Pos.DiagGraph (diag fork literal)
open R5Pos.IterGraph (route)
open OrdinalBridge.TbmsLower.Beyond (gamma joint joint_eq top_op)

theorem rising (p : Path D (fork A)) (ne : A ≠ []) : StrictMono (fun n : ℕ => R (op (fork A) (n+2))) := by
  rw [fork_eq] at p ⊢
  have g : Path D (TbmsLower.Beyond.trunk A) := p.trans (Path.append _ _)
  have r := (sound030.ofPath g).rows
  let s := joint A r
  have e (n : ℕ) : op (TbmsLower.Beyond.top A) (n+1+2) =
      A ++ TbmsLower.Beyond.block A [op (TbmsLower.Beyond.top A) (n+2)] := by
    rw [top_op p r,top_op p r]
    exact (s.rep_next (n+2)).trans (joint_eq r _)
  apply strictMono_nat_of_lt_succ
  intro n
  have q := p.next (n+1+2) ((sound030.ofPath p).always _)
  rw [e] at q
  rw [e]
  exact member_lt ne (by simp only [Valid,List.forall_mem_singleton];exact p.next _ ((sound030.ofPath p).always _))
    q List.mem_cons_self

def digits (n : ℕ) := route ++ [n+2]

theorem address (n : ℕ) : fromLimit 0 (digits n) = op (fork nested) (n+2) := by
  rw [←literal];simp [digits,fromLimit,run,List.foldl_append]

theorem reached : Path D (fork nested) := by rw [←literal];exact R5TriLower.via _

theorem low : R (fork nested) = gamma (R nested) ∧ R (fork nested) ≤ total ∧ R (fork nested) < R U := by
  have h : R nested < total := (Diag.above _).trans (DiagGraph.low.2.1.symm.trans_lt DiagGraph.low.2.2.1)
  exact ⟨price reached (by decide),(gap reached (by decide)).mp h,
    (rank_lt_iff reached Window.u_path).mpr (by decide +kernel)⟩

theorem strict (n : ℕ) : R (diag nested) < R (fromLimit 0 (digits n)) ∧
    R (fromLimit 0 (digits n)) < total ∧ R (fromLimit 0 (digits n)) < R U := by
  rw [address]
  have h := step_lt (sound030.ofPath reached) (Y:=op _ (n+2)) ⟨by decide,_,rfl⟩
  refine ⟨?_,h.trans_le low.2.1,h.trans low.2.2⟩
  apply lt_of_lt_of_le _ ((rising reached (by decide)).monotone (Nat.zero_le n))
  have t := DiagGraph.frame (A:=nested) (.inr (.inr rfl))
  have q := reached.next 2 ((sound030.ofPath reached).always _)
  rw [←t.2.1]
  exact (step_lt (sound030.ofPath (q.trans (Path.ofPrefix t.1))) (Y:=op _ 1) ⟨by decide,_,rfl⟩).trans_le
    (Star.down q (Path.ofPrefix t.1))

theorem series : StrictMono (fun n => R (fromLimit 0 (digits n))) ∧
    (⨆ n, R (fromLimit 0 (digits n))) = gamma (R nested) := by
  simp only [address]
  exact ⟨rising reached (by decide),(supremum reached).symm.trans low.1⟩

#print axioms strict
#print axioms series
end R5Pos.VerticalGraph
