import R5KWorldsInduction

/-! A nonempty family of roots. The amount spent below the common reserve
can vary without bound with the number chosen in the initial predicate. -/
set_option autoImplicit false
namespace R5KWorlds.NumF
open R5KTriple R5KCollapse OmegaY.PTO.Gap
variable {Q : Declared.Order} {Γ : Context}

theorem descending (measure : ℕ → ℕ) (down : ∀ y j, Q.full.lt y j → measure y < measure j)
    (i : ℕ) (u : (true,num i) ∈ Γ) (b : (true,noneLeast Q) ∈ Γ) :
    Tree 5 (unitFee 5 (7*measure i+7)) Γ := by
  induction i using (Nat.lt_wfRel.wf.onFun (f := measure)).induction generalizing Γ with
  | h i ih =>
    apply Tree.instanceOf b i le_rfl (by decide)
    apply Tree.mp (a := num i) (b := imp (least Q i) (test False)) (Set.mem_insert _ _)
      (Set.mem_insert_of_mem _ u) (show 3 ≤ 5 by decide)
    apply Tree.cut (a := least Q i) (show 2 ≤ 5 by decide) (reduce _ (Nat.lt_succ_self _))
    · apply Tree.mp (a := least Q i) (b := test False) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        (Set.mem_insert _ _) (Nat.zero_le _ : 0 ≤ 5)
      exact .test (Set.mem_insert _ _) id
    apply Tree.negAll (j := 1) (A := fun y => imp (num y) (test (¬Q.full.lt y i)))
      (Set.mem_insert _ _) (fun _ => le_rfl) (reduce _ (Nat.lt_succ_self _))
    intro y
    apply Tree.negImp (a := num y) (b := test (¬Q.full.lt y i)) (Set.mem_insert _ _)
      (reduce _ (Nat.lt_succ_self _))
    by_cases e : Q.full.lt y i
    · have l := down y i e
      apply Tree.lower (reduce 5 (i := 7*measure y+7) (by omega))
      exact ih y l (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (by simp only [Set.mem_insert_iff]; grind)
    exact .truth (Set.mem_insert _ _) e (reduce _ (Nat.lt_succ_self _))

theorem of_measure (measure : ℕ → ℕ) (down : ∀ y j, Q.full.lt y j → measure y < measure j) :
    Derivation Q := by
  refine ⟨5,0,le_rfl,fun i => .lower (reserve 5 (7*measure i+7)) ?_⟩
  exact descending measure down i (Set.mem_insert _ _)
    (Set.mem_insert_of_mem _ (Set.mem_singleton _))

open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second

noncomputable def usual : Declared.Order :=
  Declared.ofFull (Presentation.ofPrimrec (· < ·) Primrec.nat_lt inferInstance)

theorem usual_derivation : Derivation usual := by
  apply of_measure id
  intro y j h
  let t := Presentation.ofPrimrec (· < ·) Primrec.nat_lt inferInstance
  change Declared.padded standard none (indexOf t.index) y j at h
  simp [Declared.padded,Descent.inside,standard_order] at h
  exact h

theorem usual_strict (wo : IsWellOrder R4Forest.Below (· < ·)) :
    usual.otp < R4Forest.strictRank wo := strict_of_tree wo usual_derivation

#print axioms of_measure
#print axioms usual_strict
end R5KWorlds.NumF
