import OrdinalBridge.Refresh.Relift

/-! The upper end of the new lower interval is an explicit unmodified
sequence of iBLP operations, including both original marked rows. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Relift
open IBLP IBLP.WF030 IBLP.Shift Ordinal Nested Next
open scoped Ordinal
noncomputable section
variable {V : Diagram} {k : ℕ}

/-- Keep the original four-row block, then open a new pair and triple. -/
def stem (V : Diagram) := locked V ++
  [⟨2,[0,1,V.length+1,V.length+5],[]⟩,⟨3,[0,1,V.length+1,V.length+5,V.length+6],[]⟩]

def liftPoint (V : Diagram) := Marked.start (stem V) (V.length+5)

theorem stem_len (V : Diagram) : (stem V).length = V.length+5+1 := by
  rw [stem,locked,List.length_append,List.length_append];rfl

theorem stem_continue (V : Diagram) :
    Continue V ((Key.mk (V.length+1) []).add (V.length+5) (V.length+6) (V.length+6))
      (V.length+6) (stem V) := by
  have a := (Continue.start (V:=V)).more (.inl (.pair _ _ (by omega)))
  have h : (locked V).length = V.length + 4 := by rw [locked,List.length_append];rfl
  rw [h] at a
  have b := a.more (.inl (.triple _ _ _ (by change V.length+1 < V.length+5;omega)))
  rw [List.length_append,h,List.length_singleton,List.append_assoc] at b
  exact b

theorem lift_lt (p : Path D (liftPoint V)) (v : 0 < V.length) (h : R V < FairSeed.two k) :
    R (liftPoint V) < FairSeed.two k := by
  obtain ⟨b,l,u⟩ := all_covered h
  exact (u ((stem_continue V).cover v (stem_len V) p)).trans_lt l

theorem branches (V : Diagram) (n : ℕ) :
    op (liftPoint V) (n+2) = stem V ++ Marked.ladder (V.length+5) (n+2) :=
  all_steps (stem_len V) _

theorem branch_strict (p : Path D (liftPoint V)) (n : ℕ) :
    R (op (liftPoint V) (n+2)) < R (op (liftPoint V) (n+3)) := by
  have s := (sound030.ofPath p).next (n+3)
  rw [branches V (n+1),Marked.ladder_next _ (n+2),←List.append_assoc] at s ⊢
  rw [branches]
  exact proper_lt s (List.prefix_append _ _) (by simp [Marked.tri])

def suffix := [2,0,3,0,0,1,1,1,2,2,0,0]
def target := run op (ones 11) suffix

theorem target_path : Path D target := below_run (below_run (.here _) (List.replicate 11 1)) _

set_option maxRecDepth 24576
set_option maxHeartbeats 8000000

theorem literal : fromLimit 0 ([3,0] ++ List.replicate 11 1 ++ suffix) = target := rfl

theorem target_eq : target = liftPoint B := by cbv

theorem old_strict : R code02 < R (locked B) := by
  have d : Path D (locked B) := by
    have t := target_path
    rw [target_eq] at t
    exact t.trans (Path.ofPrefix (show locked B <+: liftPoint B from ⟨_,rfl⟩))
  have pre : closedTop B <+: locked B := ⟨_,rfl⟩
  have sl := (sound030.ofPath d).prefix pre
  have cut := closed_hop (X:=B) (leaf_prior 1) sl
  rw [code02_eq,←cut]
  exact (step_lt sl ⟨by decide,1,rfl⟩).trans (proper_lt (sound030.ofPath d) pre (by decide))

theorem lower_window : R code02 < R (locked B) ∧ R (locked B) < R target ∧
    R target < FairSeed.two 1 ∧ FairSeed.two 1 < OmegaY.PTO.Fair.gamma 2 0 ∧
    OmegaY.PTO.Fair.gamma 2 0 < OmegaY.PTO.b 3 := by
  have p := target_path
  rw [target_eq] at p ⊢
  obtain ⟨a,l⟩ := FairSeed.mu_window 1
  exact ⟨old_strict,proper_lt (sound030.ofPath p) ⟨_,rfl⟩ (by decide),
    lift_lt p (by decide) (FairSeed.small_window.2.2.2.2), (FairSeed.two_bounds 1).2.1, a.trans l⟩

#print axioms stem_len
#print axioms stem_continue
#print axioms lift_lt
#print axioms branches
#print axioms branch_strict
#print axioms target_path
#print axioms literal
#print axioms target_eq
#print axioms old_strict
#print axioms lower_window
end
end OrdinalBridge.TbmsLower.Higher.Multi.Relift
