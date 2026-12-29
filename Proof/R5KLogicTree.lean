import R5KLogicSyntax

namespace R5KLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Formula Function R4Logic
variable {α : Type} {F : Set Formula} {w c : α} {Γ Δ : List (N α)} {A B : N α}

/-- A single directed replacement of a parameter, possibly vacuous. -/
def Change (x y a b : α) := a = b ∨ (a = x ∧ b = y)

def seed (w c : α) : ℕ → α := update (fun _ => w) 1 c

noncomputable def goal (Q : Declared.Order) := tr (seed false true) true (sentence Q)

/-- The only nonlogical leaves are exact `Source.Base` instances from F,
the bounded guard and a bounded test for a particular candidate graph.
The existential proof in `source` is a syntax check, not an assignment field. -/
inductive Tree (F : Set Formula) : {α : Type} → α → α → List (N α) → Type 1 where
  | ident {α : Type} {w c : α} (A : N α) : Tree F w c [A,A.dual]
  | refl {α : Type} {w c : α} (a : α) : Tree F w c [.atom true true a a]
  | subst {α : Type} {w c x y a b d e : α} {s r : Bool} :
      Change x y a b → Change x y d e → Tree F w c
        [.atom false true x y, .atom (!s) r a d, .atom s r b e]
  | source {α : Type} {w c : α} {A : N α} (p : Formula) :
      p ∈ F → Source.Base p → (∃ σ, A = tr σ true p) → Tree F w c [A]
  | good {α : Type} {w c : α} : Tree F w c [tr (seed w c) true Small.good.form]
  | test {α : Type} {w c : α} (t : α) : Tree F w c
      [tr (update (seed w c) 2 t) false Small.surjection.form]
  | weak {α : Type} {w c : α} {Γ Δ : List (N α)} :
      Γ ⊆ Δ → Tree F w c Γ → Tree F w c Δ
  | both {α : Type} {w c : α} {Γ : List (N α)} {A B : N α} :
      Tree F w c (A :: Γ) → Tree F w c (B :: Γ) → Tree F w c (.bin true A B :: Γ)
  | left {α : Type} {w c : α} {Γ : List (N α)} {A B : N α} :
      Tree F w c (A :: Γ) → Tree F w c (.bin false A B :: Γ)
  | right {α : Type} {w c : α} {Γ : List (N α)} {A B : N α} :
      Tree F w c (B :: Γ) → Tree F w c (.bin false A B :: Γ)
  | ex {α : Type} {w c : α} {Γ : List (N α)} {P : N (Option α)} (a : α) :
      Tree F w c (P.inst a :: Γ) → Tree F w c (.quant true P :: Γ)
  | all {α : Type} {w c : α} {Γ : List (N α)} {P : N (Option α)} :
      Tree F (some w) (some c) (P :: Γ.map (N.map some)) → Tree F w c (.quant false P :: Γ)
  | cut {α : Type} {w c : α} {Γ : List (N α)} (A : N α) :
      Tree F w c (A :: Γ) → Tree F w c (A.dual :: Γ) → Tree F w c Γ

abbrev Prov (F : Set Formula) (w c : α) (Γ : List (N α)) := Nonempty (Tree F w c Γ)

/-- The interface to the finite records. All names at the root are drawn
from a two-element type. Each eigenvariable adds exactly one possibility. -/
def Root (Q : Declared.Order) := ∃ F : Set Formula, F.Finite ∧ F ⊆ Source.theory ∧
  Prov F false true [goal Q]

namespace Tree

noncomputable def height : {α : Type} → {w c : α} → {Γ : List (N α)} → Tree F w c Γ → ℕ
  | _,_,_,_, .weak _ p | _,_,_,_, .left p | _,_,_,_, .right p | _,_,_,_, .ex _ p
  | _,_,_,_, .all p => p.height + 1
  | _,_,_,_, .both p q | _,_,_,_, .cut _ p q => max p.height q.height + 1
  | _,_,_,_, _ => 0

noncomputable def cuts : {α : Type} → {w c : α} → {Γ : List (N α)} → Tree F w c Γ → ℕ
  | _,_,_,_, .weak _ p | _,_,_,_, .left p | _,_,_,_, .right p | _,_,_,_, .ex _ p
  | _,_,_,_, .all p => p.cuts
  | _,_,_,_, .both p q => max p.cuts q.cuts
  | _,_,_,_, .cut A p q => max A.depth (max p.cuts q.cuts)
  | _,_,_,_, _ => 0

noncomputable def budget (p : Tree F w c Γ) := max (p.height+1) p.cuts + 1

theorem bounds (p : Tree F w c Γ) :
    2 ≤ p.budget ∧ p.height + 1 < p.budget ∧ p.cuts < p.budget := by
  unfold budget
  omega
end Tree

namespace Prov

theorem wk (h : Prov F w c Γ) (s : Γ ⊆ Δ) : Prov F w c Δ := by
  obtain ⟨p⟩ := h
  exact ⟨.weak s p⟩

theorem both (h : Prov F w c (A :: Γ)) (k : Prov F w c (B :: Γ)) :
    Prov F w c (.bin true A B :: Γ) := by
  obtain ⟨p⟩ := h
  obtain ⟨q⟩ := k
  exact ⟨.both p q⟩

theorem join (h : Prov F w c (A :: B :: Γ)) : Prov F w c (.bin false A B :: Γ) := by
  obtain ⟨p⟩ := h
  have q : Tree F w c (.bin false A B :: B :: Γ) := .left p
  have r : Tree F w c (B :: .bin false A B :: Γ) := .weak (by
    intro a ha; simp only [List.mem_cons] at *; tauto) q
  exact ⟨.weak (Γ := .bin false A B :: .bin false A B :: Γ)
    (by intro a ha; simp only [List.mem_cons] at *; tauto) (.right r)⟩

theorem cut (A : N α) (h : Prov F w c (A :: Γ)) (k : Prov F w c (A.dual :: Γ)) :
    Prov F w c Γ := by
  obtain ⟨p⟩ := h
  obtain ⟨q⟩ := k
  exact ⟨.cut A p q⟩

theorem ident (A : N α) : Prov F w c [A,A.dual] := ⟨.ident A⟩

theorem flip (h : Prov F w c (A :: B :: Γ)) : Prov F w c (B :: A :: Γ) :=
  h.wk (by intro a ha; simp only [List.mem_cons] at *; tauto)

theorem split (h : Prov F w c [.bin false A B]) : Prov F w c [A,B] := by
  apply cut (.bin false A B) (h.wk (by simp))
  change Prov F w c [.bin true A.dual B.dual,A,B]
  exact both ((ident A).flip.wk (by simp)) ((ident B).flip.wk (by simp))

theorem detach (h : Prov F w c [A]) (k : Prov F w c [.bin false A.dual B]) :
    Prov F w c [B] := cut A (h.wk (by simp)) k.split

theorem exists' {P : N (Option α)} (a : α) (h : Prov F w c (P.inst a :: Γ)) :
    Prov F w c (.quant true P :: Γ) := by
  obtain ⟨p⟩ := h
  exact ⟨.ex a p⟩

theorem forall' {P : N (Option α)}
    (h : Prov F (some w) (some c) (P :: Γ.map (N.map some))) :
    Prov F w c (.quant false P :: Γ) := by
  obtain ⟨p⟩ := h
  exact ⟨.all p⟩
end Prov
end R5KLogic
