import R5KCollapseBatch

/-! Worlds on the permanent names. Edges are nonempty, constant-price paths. -/
set_option autoImplicit false
namespace R5KTriple
open QB QB.History R5KCollapse
variable {X Y : Type} {n : ℕ} {P : Route n}

abbrev Cheaper [LinearOrder X] (p q : Word X) := Below (· < ·) p q

def Legal [LinearOrder X] (q : Word X) := ∃ k, Generated (· < ·) k q

def Closed (q : Word X) := ∀ x, ¬ Visible q x

def shape (q : Word X) : Word Unit := rename (fun _ => ()) q

@[simp] theorem shape_rename (f : X → Y) (q : Word X) : shape (rename f q) = shape q := by
  unfold shape; rw [rename_twice]

@[simp] theorem rename_id (q : Word X) : rename id q = q := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    have h : moveRow id id a = a := by rcases a with ⟨p,s⟩; cases s <;> simp [moveRow,moveSecond]
    exact congrArg₂ List.cons h ih

theorem rename_same {q : Word X} {f : X → X} (h : ∀ x, Visible q x → f x = x) :
    rename f q = q := (rename_on (g := id) h).trans (rename_id q)

theorem Closed.rename_eq {q : Word X} (h : Closed q) (f : X → X) : rename f q = q :=
  rename_same fun x e => (h x e).elim

def E (P : Route n) (q : Word P.Name) (a b : P.Name) :=
  Relation.TransGen (fun i j => P.Edge i j q) a b

structure World (P : Route n) where
  d : P.Name
  S : Finset P.Name
  I : Finset (Word Unit)
  A : Finset ℕ
  below : ∀ a ∈ S, a < d
  nonempty : A.Nonempty

def Pay (w : World P) (q : Word P.Name) := ∃ c ∈ w.S, E P q c w.d

def Lose (ρ : ℕ → Ordinal.{0}) (o : P.Name → Ordinal.{0}) (w : World P) :=
  ∀ i ∈ w.A, o w.d < ρ i

def InPrefix (w : World P) (x a : P.Name) := a ∈ w.S ∧ a < x

def Listed (w : World P) (x : P.Name) (q : Word P.Name) :=
  shape q ∈ w.I ∧ Supported (InPrefix w x) q

def Known (w : World P) (q : Word P.Name) := shape q ∈ w.I ∧ Supported (· ∈ w.S) q

structure Place (w v : World P) (x : P.Name) (f : P.Name → P.Name) : Prop where
  mem : ∀ {a}, InPrefix w x a → f a ∈ v.S
  mono : ∀ {a b}, InPrefix w x a → InPrefix w x b → a < b → f a < f b
  left : ∀ {a}, InPrefix w x a → f a ≤ a
  shapes : w.I ⊆ v.I
  nums : w.A ⊆ v.A
  inside : ∀ {a b q}, InPrefix w x a → InPrefix w x b → Listed w x q →
    E P q a b → E P (rename f q) (f a) (f b)

abbrev Full (w v : World P) (f : P.Name → P.Name) := Place w v w.d f

structure Future (w v : World P) (x : P.Name) (f : P.Name → P.Name) : Prop extends Place w v x f where
  at_mem : x ∈ w.S
  end_le : v.d ≤ x
  terminal : ∀ {a q}, InPrefix w x a → Listed w x q → E P q a x → E P (rename f q) (f a) v.d

structure Keep (w v : World P) (q : Word P.Name) (f : P.Name → P.Name) : Prop extends Place w v w.d f where
  terminal : ∀ {a p}, a ∈ w.S → Known w p → Cheaper p q → E P p a w.d → E P (rename f p) (f a) v.d

end R5KTriple
