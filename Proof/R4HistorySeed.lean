import OrdinalBridge.Cuts
import R5UpperSeedsSmall
import R4HistoryExpand

/-! Check the published address and all child indices directly against
BTBMS.Expansion in the same syntax as `height` and `inside`. -/
set_option autoImplicit false
namespace QB.History.Phys
open BTBMS

def qB := inside [[]] [] 0 [⟨some 0,.pos 0⟩,⟨some 1,.pos 1⟩]

def follow (e : F) : List Nat → Option F
  | [] => some e
  | n :: l => (expand e n).bind (fun v => follow v l)

def addr := [2,1,2,0,1,1,0,1,0,0,1,0,0,0,2,2]

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
theorem address : follow (seed 3) addr = some qB := by cbv

theorem follow_std {e v : F} {l : List Nat} (h : IsStd e) (he : follow e l = some v) :
    IsStd v := by
  induction l generalizing e with
  | nil => cases he; exact h
  | cons n l ih =>
    rw [follow] at he
    cases h' : expand e n with
    | none => simp [h'] at he
    | some t => exact ih (.expand n h h') (by simpa [h'] using he)

theorem std_qB : IsStd qB := follow_std (.seed 3) address

private theorem unitBlocks (i n : Nat) :
    blocks (copyAt 1 1) (⟨some 1, .pos 0⟩ : Row Nat) [] i n =
      (List.range' (i+1) n).map (fun j => ⟨some j,.pos 0⟩) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [blocks,List.range'_succ,List.map_cons,ih]
    simp [copyAt,moveRow,moveSecond,shift,Nat.add_comm 1]

private theorem unitCut (n : Nat) :
    Z 0 ++ cut (Z 0) 1 (⟨some 1,.pos 0⟩ : Row Nat) n = Z (n+1) := by
  change [⟨some 0,.pos 0⟩] ++ blocks (copyAt 1 1) ⟨some 1,.pos 0⟩ [] 0 (n+1) = _
  rw [unitBlocks, Z, List.range_eq_range',List.range'_succ]
  rfl

theorem child (n : Nat) : expand qB n = some (inside [[]] [] 0 (Z n)) := by
  cases n with
  | zero =>
    exact expand_erase (P:=Z 0) (a:=⟨some 1,.pos 1⟩)
      (by simp [Supported,Visible,Z]) (by simp [Valid,Z,Shaped,Fits])
  | succ n =>
    rw [← unitCut]
    exact expand_second (valid_Z 0) (fun x hx => False.elim (invisible_Z 0 x hx))
      (d:=⟨some 0,.pos 0⟩) rfl 1 n

theorem std_block (n : Nat) : IsStd (inside [[]] [] 0 (Z n)) :=
  .expand n std_qB (child n)

#print axioms address
#print axioms child
#print axioms std_block
end QB.History.Phys
