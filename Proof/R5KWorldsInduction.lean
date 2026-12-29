import R5KWorldsUpper

/-! A common reserve above every numerical budget. The successive entries
are real cuts with an increasing number of blocks. -/
set_option autoImplicit false
namespace R5KWorlds.NumF
open R5KTriple R5KCollapse QB QB.History QB.History.Phys OmegaY.PTO.Gap

variable {L i j k : ℕ}

def strip (L k : ℕ) : Word ℕ :=
  Z (2*L+2) ++ cut (Z (2*L+2)) 0 ⟨some (2*L+3),.star⟩ k

theorem action (L k : ℕ) : Step NLT (fun _ => False) (Z (2*L+3)) (strip L k) := by
  have e : (Z (2*L+3) : Word ℕ) = Z (2*L+2) ++ [⟨some (2*L+3),.pos 0⟩] := by
    unfold Z; rw [List.range_succ (n := 2*L+3),List.map_append,List.map_singleton]
  rw [e]
  exact .act (.second (c := 0) (d := root) _ k rfl)

def unitFee (L k : ℕ) : Price :=
  ⟨strip L k,2*L+3,((action L k).mono (fun _ h => h.elim)).run⟩

theorem unit_valid (L k : ℕ) : Fee L (unitFee L k) := by
  constructor
  · intro a h
    exact ((action L k).visible h).elim (fun r => (invisible_Z _ a r).elim) False.elim
  rw [Price.lt_iff]
  change Below NLT (Z (2*L+2)) (strip L k)
  unfold strip
  obtain ⟨v,e⟩ := cut_starts (Z (2*L+2) : Word ℕ) 0 ⟨some (2*L+3),.star⟩ k
  rw [e]
  simpa using lex_prefix (Z (2*L+2)) (show Below NLT [] (⟨some (2*L+3),.star⟩ :: v) from .nil)

theorem reserve (L k : ℕ) : NextFee L (Price.top (bank L 0)) (unitFee L k) :=
  ⟨unit_valid L k,Price.lt_iff.mpr ((action L k).below (valid_Z _))⟩

theorem reduce (L : ℕ) (h : i < j) : NextFee L (unitFee L j) (unitFee L i) := by
  let A := Z (2*L+2) (X := ℕ)
  let row : Row ℕ := ⟨some (2*L+3),.star⟩
  have p : cut A 0 row i <+: cut A 0 row j := blocks_prefix _ _ _ (Nat.succ_le_succ h.le) _
  obtain ⟨v,hv⟩ := p
  have nz : v ≠ [] := by
    rintro rfl
    have len := congrArg List.length hv
    simp only [List.append_nil,cut,blocks_length] at len
    exact ne_of_lt (Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ h) (Nat.succ_pos _)) len
  refine ⟨unit_valid _ _,Price.lt_iff.mpr ?_⟩
  change Below NLT (A ++ cut A 0 row i) (A ++ cut A 0 row j)
  rw [← hv,← List.append_assoc]
  have l : Below NLT [] v := by cases v <;> [contradiction; exact .nil]
  simpa using lex_prefix (A ++ cut A 0 row i) l

variable {Q : Declared.Order} {Γ : Context} {a b : NumF}

theorem Tree.instanceOf {B : ℕ → NumF} (m : (true,NumF.all k B) ∈ Γ) (i : ℕ)
    (d : (B i).depth ≤ k) (l : k ≤ L) (p : Tree L (unitFee L j) (insert (true,B i) Γ)) :
    Tree L (unitFee L (j+1)) Γ :=
  .cut (d.trans l) (reduce _ (Nat.lt_succ_self j)) p
    (.all i (Set.mem_insert_of_mem _ m) (Set.mem_insert _ _) d)

theorem Tree.mp (m : (true,NumF.imp a b) ∈ Γ) (x : (true,a) ∈ Γ) (d : b.depth ≤ L)
    (p : Tree L (unitFee L j) (insert (true,b) Γ)) : Tree L (unitFee L (j+1)) Γ :=
  .cut d (reduce _ (Nat.lt_succ_self j)) p
    (.imp (Set.mem_insert_of_mem _ m) (Set.mem_insert_of_mem _ x) (Set.mem_insert _ _))

def earlier (k : ℕ) (R : ℕ → ℕ → Prop) (B : ℕ → NumF) (i : ℕ) :=
  all (k+1) fun j => imp (test (R j i)) (B j)

def progress (k : ℕ) (R : ℕ → ℕ → Prop) (B : ℕ → NumF) :=
  all (k+3) fun i => imp (earlier k R B i) (B i)

theorem induction_tree {R : ℕ → ℕ → Prop} {B : ℕ → NumF} (measure : ℕ → ℕ)
    (down : ∀ j i, R j i → measure j < measure i) (depths : ∀ i, (B i).depth ≤ k)
    (space : k+4 ≤ L) (i : ℕ) (prog : (true,progress k R B) ∈ Γ) (bad : (false,B i) ∈ Γ) :
    Tree L (unitFee L (5*measure i+5)) Γ := by
  induction i using (Nat.lt_wfRel.wf.onFun (f := measure)).induction generalizing Γ with
  | h i ih =>
    have ok : (imp (earlier k R B i) (B i)).depth ≤ k+3 := by
      change max (k+2) (B i).depth + 1 ≤ k+3; have := depths i; omega
    apply Tree.instanceOf prog i ok (by omega)
    apply Tree.cut (a := earlier k R B i) (show k+2 ≤ L by omega)
      (reduce L (Nat.lt_succ_self _))
    · exact .imp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _)
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ bad))
    apply Tree.negAll (j := k+1) (A := fun j => imp (test (R j i)) (B j))
      (Set.mem_insert _ _) (fun j => by change max 0 (B j).depth + 1 ≤ k+1; simpa using depths j) (reduce L (Nat.lt_succ_self _))
    intro j
    apply Tree.negImp (a := test (R j i)) (b := B j) (Set.mem_insert _ _)
      (reduce L (Nat.lt_succ_self _))
    by_cases e : R j i
    · have l := down j i e
      apply Tree.lower (reduce L (i := 5*measure j+5) (by omega))
      exact ih j l (by simp only [Set.mem_insert_iff]; grind) (Set.mem_insert _ _)
    exact .test (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) e

#print axioms induction_tree
end R5KWorlds.NumF
