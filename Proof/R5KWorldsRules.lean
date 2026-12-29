import R5KWorldsMoves

/-! Local signed rules. Distinct labels can have different supports. -/
set_option autoImplicit false
namespace R5KWorlds.Syntax
open R5KTriple R5KCollapse QB QB.History
variable {n : ℕ} {P : Route n} {T : Type} {B : Syntax P T} {ρ : ℕ → Ordinal.{0}}
  {o : IsWellOrder P.Name (· < ·)} {w v : World P} {b : Bool} {t a u : T} {q r : Word P.Name}

structure Next (ρ : ℕ → Ordinal.{0}) (o : IsWellOrder P.Name (· < ·))
    (w v : World P) (q r : Word P.Name) (f : P.Name → P.Name) : Prop extends Keep w v q f where
  lose : Lose ρ (index o) v
  pay : Pay v r

theorem decide_tag (m : Moves P) (l : Lose ρ (index o) w) (pay : Pay w q) (d : Budget q r)
    (ready : B.Ready w t) (valid : Legal (B.price false t)) (cheap : Cheaper (B.price false t) r) :
    ∃ v f, Next ρ o w v q r f ∧ (B.Holds ρ o v false (B.move f t) ∨ B.Holds ρ o v true (B.move f t)) := by
  obtain ⟨v,f,k,h,alt⟩ := attempt m l pay d ready valid cheap
  rcases alt with ⟨bad,neg⟩|no
  · exact ⟨v,f,⟨k,bad,h⟩,.inl neg⟩
  change ¬(B.Holds ρ o v true (B.move f t) → ¬Lose ρ (index o) v) at no
  push Not at no
  exact ⟨v,f,⟨k,no.2,h⟩,.inr no.1⟩

structure Cost (B : Syntax P T) (t : T) (r : Word P.Name) : Prop where
  leg : Legal (B.price true t)
  low : Cheaper (B.price true t) r
  high : Cheaper (Z 0) (B.price false t)
  sign : Cheaper (B.price true t) (B.price false t)
  cap : Cheaper (B.price false t) r

theorem fail_pos (m : Moves P) (l : Lose ρ (index o) w) (pay : Pay w q) (d : Budget q r)
    (neg : B.Holds ρ o w false t) (c : Cost B t r) :
    ∃ v f, Keep w v q f ∧ Pay v r ∧ ¬B.duty ρ o v (B.Holds ρ o v) true (B.move f t) := by
  obtain ⟨v,f,k,h,alt⟩ := attempt m l pay d neg.ready c.leg c.low
  rcases alt with ⟨bad,pos⟩|no
  · have s {b y} (hy : Visible (B.price b t) y) := whole (neg.ready (B.visible b t y hy))
    have less : Cheaper (B.price false t) q := List.lex_trans (linear P.Name).row_trans c.cap d.lt
    apply (conflict m bad pos (neg.carry k less) _ _).elim
    · rw [B.reprice,← (show Closed (X := P.Name) (Z 0) from invisible_Z _).rename_eq f]
      exact rename_inc c.high fun x _ hx => (invisible_Z _ x hx).elim
    rw [B.reprice,B.reprice]
    exact rename_inc c.sign fun _ _ hx hy => k.mono (s hx) (s hy)
  exact ⟨v,f,k,h,no⟩

theorem neg_imp (m : Moves P) (l : Lose ρ (index o) w) (pay : Pay w q) (d : Budget q r)
    (neg : B.Holds ρ o w false t) (c : Cost B t r)
    (head : ∀ f, B.view (B.move f t) = .imp (B.move f a) (B.move f u)) :
    ∃ v f, Next ρ o w v q r f ∧ B.Holds ρ o v true (B.move f a) ∧ B.Holds ρ o v false (B.move f u) := by
  obtain ⟨v,f,k,h,no⟩ := fail_pos m l pay d neg c
  simp only [duty,head,if_true] at no
  push Not at no
  exact ⟨v,f,⟨k,no.2.2,h⟩,no.1,no.2.1⟩

theorem neg_all (m : Moves P) (l : Lose ρ (index o) w) (pay : Pay w q) (d : Budget q r)
    (neg : B.Holds ρ o w false t) (c : Cost B t r)
    {acts : (P.Name → P.Name) → World P → T → Prop}
    (head : ∀ f, B.view (B.move f t) = .all (acts f)) :
    ∃ v f, Next ρ o w v q r f ∧ ∃ a, acts f v a ∧ B.Holds ρ o v false a := by
  obtain ⟨v,f,k,h,no⟩ := fail_pos m l pay d neg c
  simp only [duty,head,if_true] at no
  push Not at no
  obtain ⟨a,t,h',l'⟩ := no
  exact ⟨v,f,⟨k,l',h⟩,a,t,h'⟩

theorem neg_call (m : Moves P) (l : Lose ρ (index o) w) (pay : Pay w q) (d : Budget q r)
    (neg : B.Holds ρ o w false t) (c : Cost B t r)
    (head : ∀ f, B.view (B.move f t) = .call (B.move f a)) :
    ∃ v f, Next ρ o w v q r f ∧ B.Holds ρ o v false (B.move f a) := by
  obtain ⟨v,f,k,h,no⟩ := fail_pos m l pay d neg c
  simp only [duty,head,if_true] at no
  push Not at no
  exact ⟨v,f,⟨k,no.2,h⟩,no.1⟩

theorem member {i : ℕ} (m : Moves P) (l : Lose ρ (index o) w) (p : B.Holds ρ o w true t)
    (high : Cheaper (Z 0) (B.price true t))
    (head : ∀ f, B.view (B.move f t) = .member i) : i ∈ w.A := by
  obtain ⟨_,_,_,eq,_,d⟩ := expose m l p high
  simpa only [duty,head,if_true,eq] using d

theorem against_all (m : Moves P) (l : Lose ρ (index o) w) (p : B.Holds ρ o w true t)
    (high : Cheaper (Z 0) (B.price true t)) (neg : B.Holds ρ o w false a)
    (less : Cheaper (B.price false a) (B.price true t))
    (inst : ∀ v f, Full w v f → ∃ acts, B.view (B.move f t) = .all acts ∧ acts v (B.move f a)) : False := by
  obtain ⟨v,f,k,_,bad,d⟩ := expose m l p high
  obtain ⟨acts,e,j⟩ := inst v f k.toPlace
  simp only [duty,e,if_true] at d
  exact d _ j (neg.carry k less) bad

theorem against_imp (m : Moves P) (l : Lose ρ (index o) w) (p : B.Holds ρ o w true t)
    (high : Cheaper (Z 0) (B.price true t)) (left : B.Holds ρ o w true a)
    (right : B.Holds ρ o w false u) (small : Cheaper (B.price true a) (B.price true t))
    (less : Cheaper (B.price false u) (B.price true t))
    (head : ∀ f, B.view (B.move f t) = .imp (B.move f a) (B.move f u)) : False := by
  obtain ⟨_,_,k,_,bad,d⟩ := expose m l p high
  simp only [duty,head,if_true] at d
  exact d (left.carry k small) (right.carry k less) bad

theorem against_call (m : Moves P) (l : Lose ρ (index o) w) (p : B.Holds ρ o w true t)
    (high : Cheaper (Z 0) (B.price true t)) (neg : B.Holds ρ o w false a)
    (less : Cheaper (B.price false a) (B.price true t))
    (head : ∀ f, B.view (B.move f t) = .call (B.move f a)) : False := by
  obtain ⟨_,_,k,_,bad,d⟩ := expose m l p high
  simp only [duty,head,if_true] at d
  exact d (neg.carry k less) bad

#print axioms neg_all
#print axioms against_all
end R5KWorlds.Syntax
