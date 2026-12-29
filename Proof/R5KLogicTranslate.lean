import R5KLogicTaut
import R5KLogicReplace

namespace R5KLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Formula Function R4Logic
variable {α : Type} {F : Set Formula} {w c : α} {p q : Formula}

@[simp] theorem tr_imp (σ : ℕ → α) (p q : Formula) :
    tr σ true (p.imp q) = .bin false (tr σ false p) (tr σ true q) := rfl

theorem identity (σ : ℕ → α) (p : Formula) : Prov F w c [tr σ true p,tr σ false p] := by
  simpa only [tr_dual,Bool.not_true] using (Prov.ident (F := F) (w := w) (c := c) (tr σ true p))

theorem logical (σ : ℕ → α) (r : Logical p) : Prov F w c [tr σ true p] := by
  cases r with
  | taut t => exact truth_table σ t
  | refl => exact ⟨.refl _⟩
  | @replace x y p q ren =>
    rw [tr_imp,tr_imp,← tr_sub σ true ren]
    apply Prov.join
    apply Prov.flip
    apply Prov.join
    have e (i : ℕ) : Change (σ x) (σ y) (σ i) (update σ x (σ y) i) := by
      by_cases t : i = x <;> simp [Change,t]
    exact replace p true e
  | @introNum x y p q ren =>
    rw [tr_imp,tr]
    apply Prov.join
    apply Prov.flip
    apply Prov.exists' (σ y)
    rw [tr_inst,tr_sub σ true ren]
    exact identity _ _
  | @spec x y p q ren =>
    rw [tr_imp]
    apply Prov.join
    change Prov F w c [.quant true (tr (lift σ x) false p),tr σ true q]
    apply Prov.exists' (σ y)
    rw [tr_inst,tr_sub σ false ren]
    exact (identity _ _).flip
  | introSet ren =>
    rw [tr_imp,tr,tr_ren ren true (σ := σ) (τ := σ) (fun _ _ => rfl)]
    exact (identity _ _).flip.join
  | @specSet _ _ p q ren =>
    rw [tr_imp]
    change Prov F w c [.bin false (tr σ false p) (tr σ true q)]
    rw [tr_ren ren false (σ := σ) (τ := σ) (fun _ _ => rfl)]
    exact (identity _ _).flip.join

/-- Every open assumption is available at every assignment. The induction
hypothesis is used in the enlarged variable type in `gen` and `elim`. -/
def Uniform (F : Set Formula) (p : Formula) :=
  ∀ {α : Type} (w c : α) (σ : ℕ → α), Prov F w c [tr σ true p]

theorem rule {n : ℕ} {s : Fin n → Formula} (r : Second.Rule n s p)
    (ih : ∀ i, Uniform F (s i)) : Uniform F p := by
  intro α w c σ
  cases r with
  | logical a => exact logical σ a
  | mp e =>
    have h := ih 1 w c σ
    rw [e,tr_imp] at h
    apply Prov.detach (ih 0 w c σ)
    rw [tr_dual]
    exact h
  | gen x =>
    apply Prov.forall'
    exact ih 0 (some w) (some c) (lift σ x)
  | genSet => exact ih 0 w c σ
  | @elim s p q x e fresh =>
    have h := ih 0 (some w) (some c) (lift σ x)
    rw [e,tr_imp] at h
    rw [tr_imp,tr]
    apply Prov.join
    apply Prov.forall'
    simp only [List.map_cons,List.map_nil,tr_map]
    have same : tr (lift σ x) true q = tr (some ∘ σ) true q := by
      apply tr_congr
      intro i hi
      exact update_of_ne (show i ≠ x by rintro rfl; exact fresh hi) _ _
    rw [← same]
    exact h.split
  | elimSet e _ =>
    have h := ih 0 w c σ
    rw [e] at h
    exact h

theorem translate (sub : F ⊆ Source.theory) (d : PureProof.Proves F p) : Uniform F p := by
  induction d with
  | base t => exact (Set.notMem_empty _ t).elim
  | @hyp p t => exact fun w c σ => ⟨.source p t (sub t) ⟨σ,rfl⟩⟩
  | rule r _ ih => exact rule r.1 ih

end R5KLogic
