import R5KLogicTree

namespace R5KLogic
open OneY.PairPTO.ACA.Second Formula Function
variable {α : Type} {F : Set Formula} {w c : α} {Γ : List (N α)}

/-- All atoms currently fixed by the valuation have their opposite
literal in the side sequent. Quantified formulas are propositional atoms. -/
def Covers (σ : ℕ → α) (v : Formula → Bool) (S : Finset Formula) (Γ : List (N α)) :=
  ∀ p ∈ S, tr σ (!(v p)) p ∈ Γ

theorem truth_branch (σ : ℕ → α) (v : Formula → Bool) (p : Formula)
    (cov : Covers σ v p.atoms Γ) : Prov F w c (tr σ (p.boolEval v) p :: Γ) := by
  induction p with
  | neg p ih => simpa only [tr,boolEval,Bool.not_not] using ih cov
  | and p q ih jh =>
    have h := ih (fun a e => cov a (Finset.mem_union_left _ e))
    have k := jh (fun a e => cov a (Finset.mem_union_right _ e))
    rw [boolEval,tr]
    cases hp : p.boolEval v <;> cases hq : q.boolEval v <;> rw [hp] at h <;> rw [hq] at k
    · exact ⟨.left (Classical.choice h)⟩
    · exact ⟨.left (Classical.choice h)⟩
    · exact ⟨.right (Classical.choice k)⟩
    · exact h.both k
  | _ =>
    simp only [boolEval]
    apply (Prov.ident _).wk
    intro a e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl
    · exact List.mem_cons_self
    · rw [tr_dual]
      exact List.mem_cons_of_mem _ (cov _ (Finset.mem_singleton_self _))

/-- Split every atom once. The final node for an atom is an ordinary cut. -/
theorem truth_cases (σ : ℕ → α) (S : Finset Formula) {A : N α}
    (k : ∀ v Δ, Γ ⊆ Δ → Covers σ v S Δ → Prov F w c (A :: Δ)) : Prov F w c (A :: Γ) := by
  induction S using Finset.induction_on generalizing Γ with
  | empty => exact k (fun _ => false) Γ (by exact fun _ h => h) (by simp [Covers])
  | @insert a S fresh ih =>
    have side (b : Bool) : Prov F w c (tr σ (!b) a :: A :: Γ) := by
      apply Prov.flip
      apply ih
      intro v Δ sub h
      apply k (update v a b) Δ (fun t e => sub (List.mem_cons_of_mem _ e))
      intro p e
      rcases Finset.mem_insert.mp e with rfl|t
      · rw [update_self]; exact sub List.mem_cons_self
      rw [update_of_ne (show p ≠ a by rintro rfl; exact fresh t)]
      exact h _ t
    exact Prov.cut (tr σ true a) (side false) (by rw [tr_dual]; exact side true)

theorem truth_table (σ : ℕ → α) {p : Formula} (h : p.taut) :
    Prov F w c [tr σ true p] := by
  apply truth_cases σ p.atoms
  intro v Δ _ cov
  have k := truth_branch (F := F) (w := w) (c := c) σ v p cov
  rw [(taut_iff _).mp h v] at k
  exact k
end R5KLogic
