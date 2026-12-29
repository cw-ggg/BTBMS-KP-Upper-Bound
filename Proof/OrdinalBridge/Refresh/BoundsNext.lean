import OrdinalBridge.Refresh.Budgets
import OrdinalBridge.Refresh.Revisit
import OrdinalBridge.Refresh.Result

/-! Joint statements in the original iBLP and weak-magma orders. -/
set_option autoImplicit false
namespace OrdinalBridge.BoundsNext
open IBLP IBLP.Shift OmegaY.PTO Ordinal
open IBLP.WF030 (sound030 fromLimit)
open WeakRelay.LinkFair.Incoming WeakRelay.LinkFair.Refresh
open Second (Budget Controller)
open TbmsLower.Higher.Multi.Relift
open Deeper (inner checkpoint)
open FairSeed (two)
open scoped Ordinal
noncomputable section
set_option maxRecDepth 24576
set_option maxHeartbeats 8000000

/-- Two strictly increasing sequences of actual diagrams, with their limits. -/
theorem physical : (∀ i, R (op target (i+2)) < R (op target (i+3)) ∧ R (op target (i+3)) < R target) ∧
    (∀ i, R (op finalPoint (i+2)) < R (op finalPoint (i+3)) ∧ R (op finalPoint (i+3)) < R finalPoint) ∧
    R finalPoint = ⨆ i : ℕ, R (op finalPoint (i+2)) := by
  have p := target_path
  have u := final_path
  rw [target_eq] at p ⊢
  rw [final_eq] at u ⊢
  refine ⟨fun i => ⟨branch_strict p i,step_lt (sound030.ofPath p) ⟨by decide,i+3,rfl⟩⟩,
    fun i => ⟨repeated_strict u i,step_lt (sound030.ofPath u) ⟨by decide,i+3,rfl⟩⟩,?_⟩
  rw [TR.limit_latch u]
  exact iSup_congr fun i => congrArg R (TR.full_latch u i).symm

theorem window : R code02 < R target ∧ R target < R (op finalPoint 2) ∧
    R (op finalPoint 2) < R finalPoint ∧ R finalPoint < two 1 ∧ two 1 < Fair.gamma 2 0 ∧
    Fair.gamma 2 0 < b 3 ∧ b 3 ≤ Deeper.Revisit.rank 2 0 ∧
    Deeper.Revisit.rank 2 0 < Deeper.Revisit.rank 2 1 ∧ Deeper.Revisit.rank 2 1 < inner 2 ∧
    inner 2 < two 2 ∧ two 2 < omegaType := by
  obtain ⟨e,f,g,h,i,j⟩ := final_window
  obtain ⟨l,m,n⟩ := Deeper.Revisit.third
  exact ⟨e,f,g,h,i,j,l,m,n,(Deeper.inner_window le_rfl).2.1,FairSeed.two_lt_omega 2⟩

theorem addresses : R (fromLimit 0 ([3,0] ++ List.replicate 11 1 ++ [2,0,0,1])) <
    R (fromLimit 0 ([3,0] ++ List.replicate 11 1 ++ [2,0,3,0,0,1,1,1,2,2,0,0])) ∧
    R (fromLimit 0 ([3,0] ++ List.replicate 11 1 ++ [2,0,3,0,0,1,1,1,2,2,0,0])) <
    R (fromLimit 0 ([3,0] ++ List.replicate 11 1 ++ ([2,0,3,0,0,1,1,1,2,2,0] ++ List.replicate 9 1))) ∧
    R (fromLimit 0 ([3,0] ++ List.replicate 11 1 ++ ([2,0,3,0,0,1,1,1,2,2,0] ++ List.replicate 9 1))) < b 3 := by
  obtain ⟨e,f,g,h,i,j⟩ := final_window
  exact ⟨e,f.trans g,h.trans (i.trans j)⟩

/-- The scheduled upper bound can replace the old name 6557 in every arity. -/
theorem cofinal (i : ℕ) : omegaType = ⨆ k, Deeper.Revisit.rank (k+2) i := by
  apply le_antisymm
  · rw [omegaType_eq]
    exact Ordinal.iSup_le_iff.mpr fun k =>
      ((b_strict (show k+1 < k+3 by omega)).le.trans (Deeper.Revisit.gap (by omega : 2 ≤ k+2) i).1).trans
        (Ordinal.le_iSup (fun j => Deeper.Revisit.rank (j+2) i) k)
  rw [Deeper.cofinal]
  exact Ordinal.iSup_le_iff.mpr fun k => (Deeper.Revisit.gap (by omega : 2 ≤ k+2) i).2.1.le.trans
    (Ordinal.le_iSup (fun j => inner (j+2)) k)

/-- Even the entire seed rank can be used as the base of the controller
without reducing the old checkpoint. -/
theorem retained {k : ℕ} {q : YNext.TreeBook.Frame → ℕ} {c : Quota (game (k+2))}
    {S : Type} {t : S} (s : Controller c q S) (h : s.atPoint t = checkpoint k)
    (p : ∀ i, Budget (b (k+3)) (s.price i)) :
    s.height t = inner (k+2) ∧ ∃ i, s.fail i t ∧ ∀ {x}, Budget (b (k+3)) x → x < s.height i := by
  obtain ⟨l,_,f,_⟩ := Deeper.inner_window (by omega : 2 ≤ k+2)
  obtain ⟨δ,d,g⟩ := Second.many_uniform (LocalStatic.inner_many k) l
  have cap (i) : s.price i ≤ δ := (g (p i)).le
  have e : s.initial t = inner (k+2) := by rw [Controller.initial,h];exact Deeper.physical k q c
  have u := d.trans_eq e.symm
  have r : ω ^ s.initial t = s.initial t := by rw [e];exact f
  obtain ⟨i,m,a⟩ := s.overshoot cap u r
  exact ⟨(s.exact_height cap u r).trans e,i,m,fun v => (g v).trans a⟩

#print axioms physical
#print axioms window
#print axioms addresses
#print axioms cofinal
#print axioms retained
end
end OrdinalBridge.BoundsNext
