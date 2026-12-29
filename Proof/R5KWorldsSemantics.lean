import R5KWorldsFuture
import R5KTripleContract

/-! Signed tags. A universal can use any value available in the successor. -/
set_option autoImplicit false
namespace R5KWorlds
open R5KTriple R5KCollapse QB QB.History
variable {n : ℕ} {P : Route n} {T : Type}

inductive Head (P : Route n) (T : Type) where
  | test (p : Prop)
  | member (i : ℕ)
  | imp (a b : T)
  | all (instances : World P → T → Prop)
  | call (body : T)

structure Syntax (P : Route n) (T : Type) where
  view : T → Head P T
  support : T → Finset P.Name
  move : (P.Name → P.Name) → T → T
  price : Bool → T → Word P.Name
  identity : ∀ t, move id t = t
  twice : ∀ g f t, move g (move f t) = move (g ∘ f) t
  image : ∀ f t, support (move f t) ⊆ (support t).image f
  reprice : ∀ f b t, price b (move f t) = rename f (price b t)
  visible : ∀ b t, Supported (· ∈ support t) (price b t)

namespace Syntax
variable (B : Syntax P T) (ρ : ℕ → Ordinal.{0}) (o : IsWellOrder P.Name (· < ·))

def Ready (w : World P) (t : T) := B.support t ⊆ w.S

def Before (w : World P) (x : P.Name) (t : T) := ∀ a ∈ B.support t, InPrefix w x a

def duty (v : World P) (H : Bool → T → Prop) (b : Bool) (t : T) : Prop :=
  if b then match B.view t with
    | .test p => p ∨ ¬Lose ρ (index o) v
    | .member i => i ∈ v.A
    | .imp a c => H true a → H false c → ¬Lose ρ (index o) v
    | .all acts => ∀ a, acts v a → H false a → ¬Lose ρ (index o) v
    | .call a => H false a → ¬Lose ρ (index o) v
  else H true t → ¬Lose ρ (index o) v

def step (w : World P) (H : (v : World P) → v.d < w.d → Bool → T → Prop)
    (b : Bool) (t : T) : Prop :=
  ∃ x ∈ w.S, B.Before w x t ∧ shape (B.price b t) ∈ w.I ∧ E P (B.price b t) x w.d ∧
    ∀ (v : World P) f (r : Future w v x f), B.duty ρ o v (H v (shortened r)) b (B.move f t)

noncomputable def Holds : World P → Bool → T → Prop :=
  (o.wf.onFun (f := World.d)).fix (C := fun _ => Bool → T → Prop) (B.step ρ o)

def Good (w : World P) (x : P.Name) (b : Bool) (t : T) : Prop :=
  ∀ (v : World P) f, Future w v x f → B.duty ρ o v (B.Holds ρ o v) b (B.move f t)

variable {B ρ o} {w v : World P} {x y : P.Name} {b : Bool} {t : T}
  {f : P.Name → P.Name} {q : Word P.Name}

theorem holds_iff : B.Holds ρ o w b t ↔
    ∃ x ∈ w.S, B.Before w x t ∧ shape (B.price b t) ∈ w.I ∧ E P (B.price b t) x w.d ∧
      B.Good ρ o w x b t := by
  unfold Holds
  rw [WellFounded.fix_eq]
  rfl

theorem Good.carry (h : B.Good ρ o w x b t) (p : Place w v y f) (m : InPrefix w y x) :
    B.Good ρ o v (f x) b (B.move f t) := by
  intro u g r
  rw [B.twice]
  exact h u _ (compose p m r)

theorem Before.carry (h : B.Before w x t) (p : Place w v y f) (m : InPrefix w y x) :
    B.Before v (f x) (B.move f t) := by
  intro a ha
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (B.image f t ha)
  exact subplace p m (h z hz)

theorem Holds.ready (h : B.Holds ρ o w b t) : B.Ready w t := by
  obtain ⟨_,_,k,_⟩ := holds_iff.mp h
  exact fun a ha => (k a ha).1

theorem Holds.carry (h : B.Holds ρ o w b t) (p : Keep w v q f) (l : Cheaper (B.price b t) q) :
    B.Holds ρ o v b (B.move f t) := by
  obtain ⟨x,m,k,i,e,r⟩ := holds_iff.mp h
  have a : Known w (B.price b t) := ⟨i,fun z hz => (k z (B.visible b t z hz)).1⟩
  refine holds_iff.mpr ⟨f x,p.mem (whole m),k.carry p.toPlace (whole m),?_,?_,
    r.carry p.toPlace (whole m)⟩
  · rw [B.reprice,shape_rename]; exact p.shapes i
  rw [B.reprice]; exact p.terminal m a l e

theorem Holds.add_number (h : B.Holds ρ o w b t) (i : ℕ) : B.Holds ρ o (add w i) b t := by
  obtain ⟨x,m,k,j,e,r⟩ := holds_iff.mp h
  refine holds_iff.mpr ⟨x,m,k,j,e,?_⟩
  have a := r.carry (add_keep w i []).toPlace (whole m)
  rw [B.identity] at a
  exact a

#print axioms holds_iff
#print axioms Holds.carry
end Syntax
end R5KWorlds
