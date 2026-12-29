import R5KWorldsSemantics
import R5KTriplePrice

/-! Single reflection exposes an obligation. Triple reflection installs a
label or produces an actual successor witnessing failure. -/
set_option autoImplicit false
namespace R5KWorlds
open R5KTriple R5KCollapse QB QB.History
variable {n : ℕ} {P : Route n} {T : Type}

structure Moves (P : Route n) : Prop where
  fair : P.Fair
  reflect : ∀ {w : World P} {c q}, c ∈ w.S → E P q c w.d → Cheaper (Z 0) q →
    ∃ v f, Reflection w v c q f
  triple : ∀ {w : World P} {c q r}, c ∈ w.S → E P q c w.d → Closed q → Closed r →
    Legal r → Cheaper (Z 0) r → Cheaper r q → ∀ I, ∃ v f z x, Allocation w v c q r I f z x

structure Budget (q r : Word P.Name) : Prop where
  upper : Closed q
  lower : Closed r
  valid : Legal r
  high : Cheaper (Z 0) r
  lt : Cheaper r q

namespace Syntax
variable {B : Syntax P T} {ρ : ℕ → Ordinal.{0}} {o : IsWellOrder P.Name (· < ·)}
  {w v : World P} {b : Bool} {t : T} {q r : Word P.Name}

theorem expose (m : Moves P) (l : Lose ρ (index o) w) (h : B.Holds ρ o w b t)
    (high : Cheaper (Z 0) (B.price b t)) :
    ∃ v f, Keep w v (B.price b t) f ∧ v.A = w.A ∧ Lose ρ (index o) v ∧
      B.duty ρ o v (B.Holds ρ o v) b (B.move f t) := by
  obtain ⟨x,hx,_,_,e,g⟩ := holds_iff.mp h
  obtain ⟨v,f,k⟩ := m.reflect hx e high
  exact ⟨v,f,k.toKeep,k.same,k.lose (increasing o).monotone l,g v f k.future⟩

theorem conflict (m : Moves P) (l : Lose ρ (index o) w) (p : B.Holds ρ o w true t)
    (a : B.Holds ρ o w false t) (high : Cheaper (Z 0) (B.price false t))
    (cheap : Cheaper (B.price true t) (B.price false t)) : False := by
  obtain ⟨_,_,k,_,h,d⟩ := expose m l a high
  exact d (p.carry k cheap) h

theorem attempt (m : Moves P) (l : Lose ρ (index o) w) (pay : Pay w q) (d : Budget q r)
    (ready : B.Ready w t) (valid : Legal (B.price b t)) (cheap : Cheaper (B.price b t) r) :
    ∃ v f, Keep w v q f ∧ Pay v r ∧
      ((Lose ρ (index o) v ∧ B.Holds ρ o v b (B.move f t)) ∨
       ¬B.duty ρ o v (B.Holds ρ o v) b (B.move f t)) := by
  classical
  obtain ⟨c,hc,e⟩ := pay
  obtain ⟨v,f,z,x,a⟩ := m.triple hc e d.upper d.lower d.valid d.high d.lt {shape (B.price b t)}
  by_cases g : B.Good ρ o v x b (B.move f t)
  · have small : B.Before v x (B.move f t) := by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (B.image f t hy)
      exact ⟨a.mem (whole (ready hj)),(a.late (ready hj)).trans a.zx⟩
    refine ⟨v,f,a.toKeep,a.pay,.inl ⟨a.lose (increasing o).monotone l,
      holds_iff.mpr ⟨x,a.mx,small,?_,?_,g⟩⟩⟩
    · rw [B.reprice,shape_rename]; exact a.extra (Finset.mem_singleton_self _)
    have s {y} (hy : Visible (B.price b t) y) := whole (ready (B.visible b t y hy))
    apply a.fresh.lower m.fair
    · rw [B.reprice]; exact valid.rename (fun _ _ h k => a.mono (s h) (s k))
    · rw [B.reprice]; exact left_lt cheap fun _ h => a.left (s h)
    exact fun y h => (small _ (B.visible b _ y h)).2.le
  unfold Good at g
  push Not at g
  obtain ⟨u,j,h,bad⟩ := g
  obtain ⟨k,p⟩ := a.follow d.lower h
  rw [B.twice] at bad
  exact ⟨u,j ∘ f,k,p,.inr bad⟩

#print axioms attempt
end Syntax
end R5KWorlds
