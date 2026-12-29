import R5KLogicTranslate

namespace R5KLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Formula Function R4Logic
variable {α : Type} {F : Set Formula} {w c : α}

/-- The new eigenvariable is an arbitrary candidate graph. The negative
bounded test is only used after this variable has been introduced. -/
theorem no_surjection : Prov F w c [tr (seed w c) false (.ex 2 Small.surjection.form)] := by
  rw [tr]
  apply Prov.forall'
  have h : some ∘ seed w c = seed (some w) (some c) := by
    funext i
    by_cases t : i = 1 <;> simp [seed,t]
  rw [lift,h]
  exact ⟨.test none⟩

/-- The two cuts are made after the original derivation is translated.
There is no open hypothesis in the resulting singleton sequent. -/
theorem unguard (Q : Declared.Order) (h : Uniform F (Source.guarded Q)) :
    Prov F w c [tr (seed w c) true (sentence Q)] := by
  have t := h w c (seed w c)
  rw [Source.guarded,tr_imp,← show (tr (seed w c) true Small.good.form).dual =
      tr (seed w c) false Small.good.form from tr_dual _ true _] at t
  have k := Prov.detach ⟨Tree.good⟩ t
  change Prov F w c [.bin false (tr (seed w c) true (.ex 2 Small.surjection.form))
    (tr (seed w c) true (sentence Q))] at k
  apply Prov.cut (tr (seed w c) true (.ex 2 Small.surjection.form)) k.split
  rw [tr_dual]
  exact no_surjection.wk (by simp)

theorem compile (Q : Declared.Order) (F : Set Formula) (fin : F.Finite)
    (sub : F ⊆ Source.theory) (d : PureProof.Proves F (Source.guarded Q)) : Root Q :=
  ⟨F,fin,sub,unguard Q (translate sub d)⟩

theorem root_of_proof (Q : Declared.Order) (pr : Bare.proves Schema.KNamed Q) : Root Q := by
  obtain ⟨F,fin,sub,_,d⟩ := PureProof.guarded Q pr
  exact compile Q F fin sub d

theorem finite_budget {Q : Declared.Order} (h : Root Q) :
    ∃ (F : Set Formula) (d : Tree F false true [goal Q]) (m : ℕ),
      F.Finite ∧ F ⊆ Source.theory ∧ 2 ≤ m ∧ d.height + 1 < m ∧ d.cuts < m := by
  obtain ⟨F,fin,sub,⟨d⟩⟩ := h
  exact ⟨F,d,d.budget,fin,sub,d.bounds⟩

#print axioms translate
#print axioms compile
#print axioms root_of_proof
#print axioms finite_budget
end R5KLogic
