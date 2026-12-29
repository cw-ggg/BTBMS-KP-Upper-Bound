import OrdinalBridge.Cap.ReachCost

/-! Identify H and compute every branch using the original latch operation. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Reach
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section

def H := run op (op top 3) [0,0,1,2,0,1]
def unitRows := duo 0 1 4 0 ++ [lip 0 1 4 0]
def blocks (n : ℕ) := four ++ full 0 1 4 n

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem H_eq : H = latch Next.Upper.start unitRows := by
  rw [H,next_window,Marked.address];cbv

theorem H_path : Path IBLP.D H := below_run Next.Twin.path_three _

theorem tile_eq (n : ℕ) : tile Next.Upper.start unitRows n = duo 0 1 4 n ++ [lip 0 1 4 n] := by
  let f := TR.slide 6 3 n
  have p : f 0=0 := if_pos (by decide)
  have q : f 1=1 := if_pos (by decide)
  have r : f 5=5 := if_pos (by decide)
  have a : f 6=pin 4 n := by unfold f TR.slide pin;rw [if_neg (by decide),Nat.mul_comm n]
  have b : f 7=pin 4 n+1 := by unfold f TR.slide pin;rw [if_neg (by decide),Nat.mul_comm n];omega
  have c : f 8=pin 4 n+2 := by unfold f TR.slide pin;rw [if_neg (by decide),Nat.mul_comm n];omega
  change ([⟨2,[0,1,5,6],[]⟩,⟨3,[0,1,5,6,7],[]⟩,⟨3,[0,1,5,6,7,8],[7]⟩] : Diagram).map (pushLine f) = _
  simp only [List.map_cons,List.map_nil,pushLine,p,q,r,a,b,c];rfl

theorem series_eq (n : ℕ) : series Next.Upper.start unitRows (n+1) = blocks n := by
  induction n with
  | zero => rw [series_one];rfl
  | succ n ih => rw [series,ih,tile_eq,blocks,blocks,full_succ,List.append_assoc,List.append_assoc]

theorem H_op (n : ℕ) : op H (n+2) = blocks (n+1) := by
  have p := H_path
  rw [H_eq] at p ⊢
  rw [full_latch p,series_eq]

theorem H_rank : R H = ⨆ i : ℕ, R (blocks (i+1)) := by
  rw [expand_lim (sound030.ofPath H_path) (by rw [H_eq,latch,lastLine];exact Nat.zero_lt_succ _)]
  simp_rw [H_op]

theorem H_strict (n : ℕ) : R (op H (n+2)) < R (op H (n+3)) := by
  have p := (sound030.ofPath H_path).next (n+3)
  rw [H_op (n+1),blocks,full_succ,List.append_assoc (full ..),←List.append_assoc] at p ⊢
  rw [H_op n,blocks]
  exact proper_lt p (List.prefix_append _ _) (by simp)

theorem H_child (n : ℕ) : R (op H n) < R H :=
  step_lt (sound030.ofPath H_path) ⟨by rw [H_eq,latch];simp,n,rfl⟩

theorem start_chain : R Next.inner < R (op Next.head 2) ∧ R (op Next.head 2) < R (op H 2) := by
  have p := (sound030.ofPath Next.head_path).next 2
  have k := step_lt (sound030.ofPath Next.head_path) (Y:=op Next.head 2) ⟨by rw [Next.head_eq];simp,2,rfl⟩
  have s : Path (op Next.head 2) Next.inner := p.paths.mp ⟨[0,0],rfl⟩
  have ne : op Next.head 2 ≠ Next.inner := by rw [Next.inner,Next.head_eq,Marked.address];cbv;simp
  exact ⟨des_lt p ((pathCases s).resolve_left ne),k⟩

#print axioms H_op
#print axioms H_rank
#print axioms H_strict
#print axioms start_chain
end
end OrdinalBridge.TbmsLower.Higher.Multi.Reach
