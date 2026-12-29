import R5KWorldsUpper

/-! Conservativity of numeral tags in a larger signed language. All extra
constructors can be arbitrary, including calls and name-bearing terms. -/
set_option autoImplicit false
namespace R5KWorlds.NumF
open R5KTriple R5KCollapse QB QB.History OmegaY.PTO.Gap
variable {n : ℕ} {P : Route n} {T : Type} {B : Syntax P T}

def translate (P : Route n) (e : NumF → T) : NumF → Head P T
  | .test p => .test p
  | .num i => .member i
  | .imp a b => .imp (e a) (e b)
  | .all _ A => .all (fun _ t => ∃ i, t = e (A i))

structure Numerals (B : Syntax P T) where
  tag : NumF → T
  view : ∀ a, B.view (tag a) = translate P tag a
  empty : ∀ a, B.support (tag a) = ∅
  fixed : ∀ f a, B.move f (tag a) = tag a
  price : ∀ b a, B.price b (tag a) = Z (cost b a)

variable {ρ : ℕ → Ordinal.{0}} {o : IsWellOrder P.Name (· < ·)}

private theorem duty_iff (e : Numerals B) {v : World P}
    (ih : ∀ b a, B.Holds ρ o v b (e.tag a) ↔ H ρ o v b a) (b : Bool) (a : NumF) :
    B.duty ρ o v (B.Holds ρ o v) b (e.tag a) ↔
    (book P).duty ρ o v (H ρ o v) b a := by
  cases b with
  | false => exact imp_congr (ih true a) Iff.rfl
  | true =>
    simp only [Syntax.duty,if_true,e.view]
    cases a with
    | test | num => rfl
    | imp a c => exact imp_congr (ih true a) (imp_congr (ih false c) Iff.rfl)
    | all k A =>
      constructor
      · rintro h _ ⟨i,rfl⟩ neg
        exact h _ ⟨i,rfl⟩ ((ih false _).mpr neg)
      rintro h _ ⟨i,rfl⟩ neg
      exact h _ ⟨i,rfl⟩ ((ih false _).mp neg)

theorem Numerals.holds_iff (e : Numerals B) (w : World P) (b : Bool) (a : NumF) :
    B.Holds ρ o w b (e.tag a) ↔ H ρ o w b a := by
  induction w using (o.wf.onFun (f := World.d)).induction generalizing b a with
  | h w ih =>
    rw [H,Syntax.holds_iff,Syntax.holds_iff,e.price]
    apply exists_congr
    intro x
    apply and_congr_right
    intro _
    have before : B.Before w x (e.tag a) ↔ (book P).Before w x a := by
      unfold Syntax.Before
      rw [e.empty]
      rfl
    rw [before]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    unfold Syntax.Good
    apply forall_congr'
    intro v
    apply forall_congr'
    intro f
    apply imp_congr_right
    intro r
    rw [e.fixed]
    exact duty_iff e (ih v (shortened r)) b a

theorem Numerals.countermodel (e : Numerals B) {Q : Declared.Order} (m : Moves P)
    {L k : ℕ} (len : 5 ≤ L) {w : World P} (l : Lose (rank Q) (index o) w)
    (p : PaidAt L (k+9) w) (i : ℕ) (mem : i ∈ w.A) :
    ∃ v, Lose (rank Q) (index o) v ∧ PaidAt L k v ∧ B.Holds (rank Q) o v true (e.tag (.num i)) ∧
      B.Holds (rank Q) o v true (e.tag (noneLeast Q)) := by
  obtain ⟨v,h,c,u,a⟩ := counterexample m len l p i mem
  exact ⟨v,h,c,(e.holds_iff _ _ _).mpr u,(e.holds_iff _ _ _).mpr a⟩

#print axioms Numerals.holds_iff
#print axioms Numerals.countermodel
end R5KWorlds.NumF
