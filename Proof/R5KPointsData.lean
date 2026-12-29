import R5KVectorOrder
namespace R5KPoints
open GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
    {f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : X → U}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z : U}
open R5KVector

def Edge (V : Relation U) (d g q x b : U) :=
  ∃ s, Mem V s d ∧ Graph.Pair V s b q ∧ Graph.Entry V g s x

def Place (V : Relation U) (n b f : U) :=
  Vec V b n f ∧ ∀ i, Mem V i n → ∀ j, Mem V j n → Mem V i j →
    ∀ x, Mem V x b → ∀ y, Mem V y b → Graph.Entry V f i x → Graph.Entry V f j y → Mem V x y

def Template (V : Relation U) (w k n t : U) :=
  Vec V w k t ∧ ∀ i, Mem V i k → ∀ j, Mem V j w → Graph.Entry V t i j → Upto V n j

def Eval (V : Relation U) (k n top t f q : U) :=
  ∀ i, Mem V i k → (Graph.Entry V t i n → Graph.Entry V q i top) ∧
    ∀ j, Mem V j n → Graph.Entry V t i j →
      ∀ x, Mem V x top → Graph.Entry V f j x → Graph.Entry V q i x

def Freeze (V : Relation U) (n a f h : U) :=
  ∀ i, Mem V i n → ∀ x, Mem V x a → Graph.Entry V f i x → Graph.Entry V h i x

def Atom (D : Stage V a k) (g n f b t i j q : U) :=
  Eval V k n D.labels t f q ∧ ∃ x, Mem V x D.labels ∧ Graph.Entry V f i x ∧
    ∃ y, Mem V y D.labels ∧ ((Mem V j n ∧ Graph.Entry V f j y) ∨ (j=n ∧ y=b)) ∧
      Edge V D.d g q x y

def Replay (D : Stage V a k) (g q x b n f h : U) :=
  Place V n x h ∧ Freeze V n x f h ∧
  ∀ t, Template V D.C.omega k n t → ∀ i, Mem V i n → ∀ j, Upto V n j →
    ∀ r, Mem V r D.keys → Atom D g n f b t i j r →
    (j=n → R5KVector.Earlier V D.alphabet k r q) → ∃ s, Mem V s D.keys ∧ Atom D g n h x t i j s

structure Band (D : Stage V a k) (g p e : U) : Prop where
  start : Mem V D.C.omega p
  lt : Mem V p e
  bound : Mem V e a
  seed : ∀ q, Mem V q D.keys → Edge V D.d g q p e
  shape : ∀ {b q x}, Mem V b D.labels → Mem V q D.keys → Mem V x D.labels →
    Edge V D.d g q x b → Mem V x b
  weaken : ∀ {b q x r}, Mem V b D.labels → Mem V q D.keys → Mem V x D.labels →
    Edge V D.d g q x b → Mem V r D.keys → R5KVector.Earlier V D.alphabet k r q → Edge V D.d g r x b
  reflect : ∀ {b q x n f}, Mem V b D.labels → Mem V q D.keys → Mem V x D.labels →
    Edge V D.d g q x b → Mem V n D.C.omega → Place V n b f → ∃ h, Replay D g q x b n f h

end
end R5KPoints
