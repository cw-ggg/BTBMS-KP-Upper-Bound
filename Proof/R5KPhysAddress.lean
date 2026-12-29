import R5KPhysSpare

/-! Expand the spare control on column one across the empty root. Every
finite supported price can then be written at a sufficiently large owner. -/
set_option autoImplicit false
namespace QB.History.Phys
open BTBMS
variable {n u : Nat} {U : Word Nat}

def baseCol (n i : Nat) : Column := [(i,height (i+1) (Z n))]
def base (n u : Nat) : List Column := [] :: (List.range u).map (baseCol n)

private def next (n j : Nat) (a : F) : F :=
  .node (Tree.mapCol (shiftVal 0 (j-1)) [(0,height 1 (Z n))] :: a.cols)

private theorem next_eq (n j : Nat) (a : F) :
    (next n (j+1) a).cols = baseCol n j :: a.cols := by
  have empty : Supported (· < 0) (Z n : Word Nat) :=
    fun x hx => False.elim (invisible_Z n x hx)
  simp [next,Tree.cols,Tree.mapCol,baseCol,shiftVal,outer_shift (Nat.zero_le 1),
    rename_fixed empty 0 j le_rfl,shift,Nat.add_comm 1]

private theorem copies (n k : Nat) (a : F) :
    (iterDown (next n) k a).cols = (List.range k).map (baseCol n) ++ a.cols := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [iterDown,ih,next_eq,List.range_succ,List.map_append,List.append_assoc]; rfl

theorem expand_base (n k : Nat) :
    expand (withBare [[]] [] 0 (Z n)) k = some (.node (base n k)) := by
  simp [expand,withBare,tailLayer,tailLayerCols,tailLayerCol,Tree.cols,Tree.empty,
    isSpecial,rootLayer,rootLayerAux,rootAt,skipLayers,tailNum,leftCount,lastEntry?,
    rootAppendingStart,scanCount,replaceAt,ascendReplace,Tree.mapCol]
  change [] :: (iterDown (next n) k .empty).cols = _
  rw [copies]
  simp [base,Tree.empty,Tree.cols]

@[simp] theorem base_length (n u : Nat) : (base n u).length = u+1 := by simp [base]

theorem base_last (n u : Nat) :
    Tree.node (base n (u+1)) = inside (base n u) [] u (Z n) := by
  simp [base,baseCol,inside,frame,height,Tree.cols,List.range_succ]

/-- Check the donor condition directly on physical columns. No assumptions
on later entries of a donor are needed. -/
theorem stable_of_heads {O : List Column} {S : Column} {y : Nat}
    (pos : 0 < O.length) (zero : O[0]? = some [])
    (early : ∀ j, j+1 < O.length → ∃ P t, O[j+1]? = some ((j,height (j+1) P) :: t))
    (last : (S = [] ∧ y+1 = O.length) ∨
      ∃ j P t, j+1 = O.length ∧ S = (j,height (j+1) P) :: t) : Stable O S y := by
  unfold Stable rawFrame
  refine ⟨?_,pos,?_,?_,?_⟩
  · simp [R4Validity.columns,Tree.cols]
  · simp [R4Validity.columns,Tree.cols,zero,R4Validity.col_nil]
  · intro i hi lt
    obtain _|j := i
    · omega
    obtain ⟨P,t,e⟩ := early j lt
    refine ⟨R4Validity.col ((j,height (j+1) P) :: t),?_,R4Validity.enc (height (j+1) P),
      t.map R4Validity.cell,?_,starts_height _ _⟩
    · simp [R4Validity.columns,Tree.cols,e]
    · rw [R4Validity.entries]; rfl
  · rcases last with ⟨rfl,h⟩|⟨j,P,t,eq,rfl⟩
    · exact .inl ⟨rfl,h⟩
    · refine .inr ⟨R4Validity.enc (height (j+1) P),t.map R4Validity.cell,?_,?_⟩
      · simp [R4Validity.entries,R4Validity.cell,eq]
      · rw [← eq]; exact starts_height _ _

theorem base_stable (n u : Nat) : Stable (base n u) [] u := by
  refine stable_of_heads (by simp) rfl ?_ (.inl ⟨rfl,by simp⟩)
  intro j lt
  have hj : j < u := by simpa using lt
  exact ⟨Z n,[],by simp [base,baseCol,hj]⟩

theorem address_parts (g : Generated NLT n U) (hs : Supported (· < u+1) U) :
    ∃ l k, l ≠ [] ∧ follow (inside [[]] [] 0 (Z (n+1))) l = some (withBare [[]] [] 0 (Z n)) ∧
      follow (inside (base n u) [] u (Z n)) k = some (inside (base n u) [] u U) := by
  obtain ⟨l,ne,h⟩ := block_spare n
  have std := follow_std (std_block _) h
  have exp := expand_base n (u+1)
  rw [base_last] at exp
  have supp : Supported (· < (base n u).length) U := by rwa [base_length]
  obtain ⟨k,hk⟩ := realize_run (base_stable n u).pending ((exact_support natLinear g).mpr supp)
    (valid_Z _) (fun x hx => False.elim (invisible_Z _ x hx)) (.expand _ std exp)
  exact ⟨l,k,ne,h,hk⟩

theorem address_at (g : Generated NLT n U) (hs : Supported (· < u+1) U) :
    ∃ l k, l ≠ [] ∧ follow qB ((n+1) :: (l ++ (u+1) :: k)) = some (inside (base n u) [] u U) := by
  obtain ⟨l,k,ne,h,hk⟩ := address_parts g hs
  exact ⟨l,k,ne,by rw [follow,child,Option.bind_some,follow_append,h,Option.bind_some,
    follow,expand_base,base_last,Option.bind_some,hk]⟩

theorem support_sum (U : Word Nat) : Supported (· < (inventory U).sum+1) U := by
  intro x hx
  exact Nat.lt_succ_of_le (List.le_sum_of_mem (mem_inventory.mpr hx))

theorem seed_any_address (g : Generated NLT n U) :
    let u := (inventory U).sum
    ∃ l k, l ≠ [] ∧ follow (seed 3) (addr ++ (n+1) :: (l ++ (u+1) :: k)) =
      some (inside (base n u) [] u U) := by
  obtain ⟨l,k,ne,h⟩ := address_at g (support_sum U)
  exact ⟨l,k,ne,by rw [follow_append,address]; exact h⟩

/-- The source and target are compared at a single sufficiently large owner.
They may come from different history seeds. The suffix after reaching the
source is nonempty, both for the exact target and for the spare-head target. -/
theorem lower_at {m : Nat} {V : Word Nat}
    (g : Generated NLT n U) (h : Generated NLT m V) (lt : Below NLT V U)
    (su : Supported (· < u+1) U) (sv : Supported (· < u+1) V) :
    ∃ l, follow (seed 3) (addr ++ (n+1) :: l) = some (inside (base n u) [] u U) ∧
      NonemptyReach (inside (base n u) [] u U) (inside (base n u) [] u V) ∧
      NonemptyReach (inside (base n u) [] u U) (withBare (base n u) [] u V) := by
  obtain ⟨l,k,_,p⟩ := address_at g su
  have std := follow_std std_qB p
  have hu : Supported (· < (base n u).length) U := by rwa [base_length]
  have hv : Supported (· < (base n u).length) V := by rwa [base_length]
  have cmp := (key_iff sv hu).mpr lt
  exact ⟨l ++ (u+1) :: k,by rw [follow_append,address]; exact p,
    (base_stable n u).lower g h hu sv hv std cmp,
    (base_stable n u).lower_spare g h hu sv hv std cmp⟩

theorem lower_any_address {m : Nat} {V : Word Nat}
    (g : Generated NLT n U) (h : Generated NLT m V) (lt : Below NLT V U) :
    let u := (inventory (U ++ V)).sum
    ∃ l, follow (seed 3) (addr ++ (n+1) :: l) = some (inside (base n u) [] u U) ∧
      NonemptyReach (inside (base n u) [] u U) (inside (base n u) [] u V) ∧
      NonemptyReach (inside (base n u) [] u U) (withBare (base n u) [] u V) :=
  lower_at g h lt (fun x hx => support_sum _ x (visible_append.mpr (.inl hx)))
    (fun x hx => support_sum _ x (visible_append.mpr (.inr hx)))

#print axioms seed_any_address
#print axioms lower_any_address
end QB.History.Phys
