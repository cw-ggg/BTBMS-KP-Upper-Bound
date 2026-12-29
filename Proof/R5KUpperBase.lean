import R4LogicTransfer
import R4ForestK

/-! The positive fragment of the cut-bound-two readout, strict-bound §丁5.
The predicates in a sequent are interpretations of bounded matrices. A record
only exposes local rules. No semantic truth of its conclusion is a field. -/
set_option autoImplicit false
namespace R5KUpper
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic R4Forest

variable {X J H : Type} [LinearOrder J] [LinearOrder H]

inductive Pos (X : Type) where
  | small (p : Prop)
  | witness (D : X → Prop)
  | family (a : X) (D : X → X → Prop)

abbrev Seq (X : Type) := Set (Pos X)

def target (V : Relation X) (Q : Declared.Order) : Seq X := {.witness (root V Q)}

def collect (V : Relation X) (a : X) (D : X → X → Prop) (z : X) : Prop :=
  ∀ x, Mem V x a → ∃ y, Mem V y z ∧ D x y

/-- Local rules after rank-one negative universal inversion. The family rule
allows a different premise for each member. Collection takes a single premise. -/
inductive Step (V : Relation X) (b : X → J) (Γ : Seq X) (Next : J → Seq X → Prop)
    (s : J) (Fits : J → Prop) : Prop where
  | initial {p : Prop} : .small p ∈ Γ → p → Step V b Γ Next s Fits
  | rep : Next s Γ → Step V b Γ Next s Fits
  | choose {D : X → Prop} {u : X} : .witness D ∈ Γ → Fits (b u) →
      Next s (insert (.small (D u)) Γ) → Step V b Γ Next s Fits
  | split {a : X} {D : X → X → Prop} : .family a D ∈ Γ → b a ≤ s →
      (∀ x, Mem V x a → Next (max s (b x)) (insert (.witness (D x)) Γ)) →
      Step V b Γ Next s Fits
  | gather {a : X} {D : X → X → Prop} : .witness (collect V a D) ∈ Γ →
      Next s (insert (.family a D) Γ) → Step V b Γ Next s Fits
  | cut₀ (p : Prop) : Next s (insert (.small p) Γ) → Next s (insert (.small (¬p)) Γ) →
      Step V b Γ Next s Fits
  | cut₁ (D : X → Prop) : Next s (insert (.witness D) Γ) →
      (∀ u, Next (max s (b u)) (insert (.small (¬D u)) Γ)) → Step V b Γ Next s Fits

/-- Heights, supports and the collapse comparison. The comparison is needed
only for heights whose stored support includes all the height letters. -/
structure Scale (J H : Type) [LinearOrder J] [LinearOrder H] where
  L : J → J
  key : H → J → J
  covers : H → J → Prop
  above : ∀ {h s}, covers h s → s < key h s
  closed : ∀ {h s i}, covers h s → i < key h s → L i < key h s
  compare : ∀ {g t h s}, covers g t → covers h s → g < h → t < key h s → key g t < key h s

def Fits (L : J → J) (s t : J) : Prop := ∃ n : ℕ, t ≤ L^[n] s

abbrev Records (X J H : Type) := H → J → Seq X → Prop

def Next (C : Scale J H) (R : Records X J H) (h : H) (s : J) (Γ : Seq X) : Prop :=
  ∃ g t, g < h ∧ Fits C.L s t ∧ R g t Γ

structure Reads (V : Relation X) (b : X → J) (C : Scale J H) (R : Records X J H) : Prop where
  covered : ∀ {h s Γ}, R h s Γ → C.covers h s
  step : ∀ {h s Γ}, R h s Γ → Step V b Γ (Next C R h) s (Fits C.L s)

/-- It suffices to represent each used layer. -/
def Layers (V : Relation X) (b : X → J) (C : Scale J H) (R : Records X J H) : Prop :=
  ∀ {h s Γ}, R h s Γ → ∃ z, b z ≤ C.key h s ∧ ∀ y, Mem V y z ↔ b y < C.key h s

/-- Only the strict key segment below this particular root is ranked. -/
def Packet (Q : Declared.Order) : Prop :=
  ∃ (X J H : Type) (_ : LinearOrder J) (_ : LinearOrder H)
    (V : Relation X) (b : X → J) (C : Scale J H) (R : Records X J H) (h : H) (s : J),
    Ext V ∧ Birth V b ∧ Layers V b C R ∧ Reads V b C R ∧ R h s (target V Q) ∧
    ∃ e : Set.Iio (C.key h s) → Below, StrictMono e

def Compile (A : Declared.Order → Prop) : Prop :=
  ∀ (Q : Declared.Order) (F : Set Formula), F.Finite → F ⊆ Source.theory →
    PureProof.Proves F (Source.guarded Q) → A Q

end R5KUpper
