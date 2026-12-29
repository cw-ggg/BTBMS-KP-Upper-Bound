import R5KWorldsFees

/-! Signed tableaux over the number fragment. The positive implication and
universal rules are expressed as clashes, so a cut supplies each decision. -/
set_option autoImplicit false
namespace R5KWorlds.NumF
open R5KTriple R5KCollapse QB QB.History OmegaY.PTO.Gap

inductive Tree (L : ℕ) : Price → Context → Prop where
  | clash {q Γ a} : (true,a) ∈ Γ → (false,a) ∈ Γ → Tree L q Γ
  | test {q Γ p} : (true,.test p) ∈ Γ → ¬p → Tree L q Γ
  | truth {q Γ p r} : (false,.test p) ∈ Γ → p → NextFee L q r → Tree L q Γ
  | imp {q Γ a b} : (true,.imp a b) ∈ Γ → (true,a) ∈ Γ → (false,b) ∈ Γ → Tree L q Γ
  | all {q Γ j A} (i : ℕ) : (true,.all j A) ∈ Γ → (false,A i) ∈ Γ → (A i).depth ≤ j → Tree L q Γ
  | cut {q Γ a r} : a.depth ≤ L → NextFee L q r → Tree L r (insert (true,a) Γ) →
      Tree L r (insert (false,a) Γ) → Tree L q Γ
  | negImp {q Γ a b r} : (false,.imp a b) ∈ Γ → NextFee L q r →
      Tree L r (insert (false,b) (insert (true,a) Γ)) → Tree L q Γ
  | negAll {q Γ j A r} : (false,.all j A) ∈ Γ → (∀ i, (A i).depth ≤ j) → NextFee L q r →
      (∀ i, Tree L r (insert (false,A i) Γ)) → Tree L q Γ
  | lower {q Γ r} : NextFee L q r → Tree L r Γ → Tree L q Γ

variable {n L : ℕ} {P : Route n} {q : Price} {Γ : Context}
  {ρ : ℕ → Ordinal.{0}} {o : IsWellOrder P.Name (· < ·)} {w : World P}

theorem Tree.closed (m : Moves P) (t : Tree L q Γ) (f : Fee L q)
    (l : Lose ρ (index o) w) (p : Pay w (value P q)) (u : Real ρ o L w Γ) : False := by
  induction t generalizing w with
  | clash x y => exact conflict m l (u x).2 (u y).2
  | test x no => exact no (NumF.truth m l (u x).2)
  | truth x yes h =>
    obtain ⟨_,_,_,_,d⟩ := Syntax.fail_pos m l p (f.budget h) (u x).2 (h.1.cap (u x).1)
    exact d (Or.inl yes)
  | imp e x y => exact against_imp m l (u e).2 (u x).2 (u y).2
  | all i x y d =>
    exact Syntax.against_all m l (u x).2 (hi _ _) (u y).2 (child _ (Nat.lt_succ_of_le d))
      (fun _ _ _ => ⟨_,rfl,i,rfl⟩)
  | @cut q Γ a r d j _ _ pos neg =>
    obtain ⟨_,_,h,y⟩ := Syntax.decide_tag (B := book P) (t := a) m l p (f.budget j)
      (Finset.empty_subset _) ⟨_,.nil⟩ (j.1.small false d)
    rcases y with y|y
    · exact neg j.1 h.lose h.pay (Real.extend (u.carry f h.toKeep) d y)
    exact pos j.1 h.lose h.pay (Real.extend (u.carry f h.toKeep) d y)
  | @negImp q Γ a b r x j _ ih =>
    obtain ⟨d,y⟩ := u x
    obtain ⟨_,_,h,ha,hb⟩ := Syntax.neg_imp (a := a) (u := b) m l p (f.budget j) y (j.1.cap d)
      (fun _ => rfl)
    change max a.depth b.depth + 1 ≤ L at d
    exact ih j.1 h.lose h.pay (Real.extend (Real.extend (u.carry f h.toKeep) (a := a) (by omega) ha)
      (a := b) (by omega) hb)
  | @negAll q Γ j A r x d e _ ih =>
    obtain ⟨bound,y⟩ := u x
    obtain ⟨_,_,h,_,⟨i,rfl⟩,t⟩ := Syntax.neg_all (acts := fun _ _ b => ∃ i, b = A i)
      m l p (f.budget e) y (e.1.cap bound) (fun _ => rfl)
    exact ih i e.1 h.lose h.pay (Real.extend (u.carry f h.toKeep)
      ((d i).trans ((Nat.le_succ _).trans bound)) t)
  | lower e _ ih =>
    obtain ⟨c,hc,k⟩ := p
    exact ih e.1 l ⟨c,hc,k.lower m.fair e.1.legal (price_lt e.1.none e.2)
      (fun _ h => (e.1.closed _ h).elim)⟩ u

#print axioms Tree.closed
end R5KWorlds.NumF
