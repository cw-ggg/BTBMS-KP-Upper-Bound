import R5KLogicTree

namespace R5KLogic
open OneY.PairPTO.ACA.Second Formula Function
variable {α : Type} {F : Set Formula} {w c : α} {A B C D E : N α}

private theorem replace_bin (p : Prov F w c [A,C,E]) (q : Prov F w c [B,D,E]) :
    Prov F w c [.bin true A B,.bin false C D,E] := by
  apply Prov.both
  · exact Prov.flip ⟨.left (Classical.choice p.flip)⟩
  exact Prov.flip ⟨.right (Classical.choice q.flip)⟩

private theorem replace_ex {σ τ : ℕ → α} {x y : α} {i : ℕ} {p : Formula}
    (h : Prov F (some w) (some c) [tr (lift σ i) false p,tr (lift τ i) true p,
      .atom false true (some x) (some y)]) :
    Prov F w c [tr σ false (.ex i p),tr τ true (.ex i p),.atom false true x y] := by
  rw [tr]
  apply Prov.forall'
  simp only [List.map_cons,List.map_nil,tr_map,N.map]
  apply Prov.flip
  rw [tr]
  apply Prov.exists' none
  rw [tr_inst]
  exact h.flip

/-- Equality replacement is proved by formula induction, including
under binders. Only `Tree.subst` on two atomic occurrences is primitive. -/
theorem replace {σ τ : ℕ → α} {x y : α} (p : Formula) (s : Bool)
    (h : ∀ i, Change x y (σ i) (τ i)) :
    Prov F w c [tr σ (!s) p,tr τ s p,.atom false true x y] := by
  induction p generalizing α s with
  | eq | rel | mem =>
    simp only [tr]
    exact Prov.wk ⟨.subst (s := s) (h _) (h _)⟩ (by
      intro a e; simp only [List.mem_cons,List.not_mem_nil,or_false] at *; tauto)
  | neg _ ih => exact ih _ h
  | and _ _ ih jh =>
    cases s
    · exact replace_bin (ih false h) (jh false h)
    exact (replace_bin (ih true h).flip (jh true h).flip).flip
  | ex i _ ih =>
    have l (j : ℕ) : Change (some x) (some y) (lift σ i j) (lift τ i j) := by
      by_cases e : j = i
      · exact .inl (by simp [lift,e])
      simpa [Change,lift,e] using h j
    cases s
    · exact (replace_ex (ih false l).flip).flip
    exact replace_ex (ih true l)
  | exSet _ _ ih => exact ih _ h

end R5KLogic
