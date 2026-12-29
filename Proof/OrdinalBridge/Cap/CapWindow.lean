import OrdinalBridge.Cap.CapTop

/-! The second star above the retained root and its actual branches. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Next
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section

def head := run op (op top 3) [0,0,1,2,0,1,2]
def base := op head 0
def inner := op (op (op head 2) 0) 0

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem head_path : Path IBLP.D head := below_run (top_path.next 3 ((sound030.ofPath top_path).always _)) _
theorem base_path : Path IBLP.D base := head_path.next _ ((sound030.ofPath head_path).always _)
theorem inner_path : Path IBLP.D inner := below_run head_path [2,0,0]

theorem head_eq : head = Q ++ [⟨2,[0,1,5,9],[]⟩,⟨3,[0,1,5,9,10],[]⟩,⟨3,[0,1,5,9,10,11],[10]⟩] := by
  rw [head,next_window,Marked.address];cbv

theorem base_eq : base = fork ++ [⟨3,[0,1,5,9,10],[]⟩] := by
  rw [base,head_eq,fork_eq,Marked.address];cbv

theorem inner_eq : inner = Marked.start base 9 := by
  rw [inner,head_eq,base_eq,fork_eq,Marked.address];cbv

theorem len_base : base.length = 10 := by rw [base_eq,fork_eq,Marked.address];rfl

theorem base_build : Build ((Key.mk 5 []).add 9 10 10) 10 base := by
  have a := Build.start.next (.inl (.pair _ _ (by decide)))
  rw [show Q.length = 8 by rw [Marked.address];rfl] at a
  have b := a.next (.inl (.triple _ _ _ (by decide)))
  rw [List.length_append,show Q.length = 8 by rw [Marked.address];rfl,List.length_singleton] at b
  rw [base_eq,fork_eq]; exact b

variable {V : Diagram} {m : Key} {c : ℕ}
theorem build_ladder (s : Build (m.add c (c+1) (c+1)) (c+1) V) (len : V.length = c+1) (N : ℕ) :
    Built (V ++ ladder c N) := by
  induction N generalizing V m c with
  | zero => simp only [ladder,List.append_nil];exact ⟨_,_,s⟩
  | succ N ih =>
    have s₁ := s.next (.inr ⟨m,c,c+1,c+1,Sub.refl _,.one _⟩)
    rw [len] at s₁
    have s₂ := s₁.next (.inr ⟨m,c,c+1,c+2,Sub.refl _,.two _ _⟩)
    rw [List.length_append,len,List.length_singleton] at s₂
    have s₃ := s₂.next (.inr ⟨m,c,c+1,c+2,Sub.refl _,.three _ _ (by omega)⟩)
    simp only [List.length_append,len,List.length_singleton,List.append_assoc] at s₃
    rw [ladder,←List.append_assoc]
    exact ih (c:=c+3) (m:=m.add c (c+1) (c+2)) s₃ (by rw [List.length_append,len];rfl)

theorem inner_active : 0 < (active inner).pivot := by
  rw [inner_eq,Marked.start,lastLine];exact Nat.zero_lt_succ _

theorem inner_op (n : ℕ) : op inner (n+2) = base ++ ladder 9 (n+2) := by
  have l : (base ++ tri 9).length = 12+1 := by rw [List.length_append,len_base];rfl
  rw [expand_op inner_active,expand,inner_eq,Link.copies_tail,Marked.slide len_base,Marked.raw l,
    show (Marked.start base 9).length-1 = (base ++ tri 9).length by simp [Marked.start],List.drop_left,
    show (Marked.start base 9).dropLast = base ++ tri 9 by rw [Marked.start,List.dropLast_concat],
    ladder.eq_2 9 (n+1),←List.append_assoc]
  exact dry_ladder l _ _

theorem inner_rank : R inner = ⨆ n : ℕ, R (base ++ ladder 9 (n+2)) := by
  rw [expand_lim (sound030.ofPath inner_path) inner_active];simp_rw [inner_op]

theorem inner_strict (n : ℕ) : R (op inner (n+2)) < R (op inner (n+3)) := by
  have p := (sound030.ofPath inner_path).next (n+3)
  rw [inner_op (n+1),ladder_next 9 (n+2),←List.append_assoc] at p ⊢
  rw [inner_op n]
  exact proper_lt p (List.prefix_append _ _) (by simp [tri])

#print axioms inner_eq
#print axioms base_build
#print axioms inner_op
#print axioms inner_rank
#print axioms inner_strict
end
end OrdinalBridge.TbmsLower.Higher.Multi.Next
