import R4LogicPure
import R4LogicAux

/-! The two negative past queries in the readback. Their existence is a
local hypothesis only for the indicated classes. The label order need
not be externally well founded. -/
namespace R4Logic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Reduct Formula Function
universe u
variable {U : Type} {V : Relation U} {α : Type u} [LinearOrder α]
  {b : U → α} {hat : ℕ → U} {w z : U}

def Past (D : α → Prop) := ∃ Y : α → Prop, ∀ t, Y t ↔ D t ∧ ¬∃ s, s < t ∧ Y s

theorem Past.minimum {D : α → Prop} (h : Past D) (non : ∃ t, D t) :
    ∃ t, D t ∧ ∀ s, D s → ¬s < t := by
  obtain ⟨Y,eqn⟩ := h
  have inhabited : ∃ t, Y t := by
    obtain ⟨t,d⟩ := non
    by_contra no
    exact no ⟨t,(eqn t).mpr ⟨d,fun ⟨s,_,u⟩ => no ⟨s,u⟩⟩⟩
  obtain ⟨t,y⟩ := inhabited
  obtain ⟨d,low⟩ := (eqn t).mp y
  refine ⟨t,d,fun s e l => low ⟨s,l,(eqn s).mpr ⟨e,?_⟩⟩⟩
  exact fun ⟨r,k,m⟩ => low ⟨r,k.trans l,m⟩

theorem Past.image {P : U → Prop} (h : Past (fun t => ∃ x, P x ∧ b x = t)) : Minima b P := by
  rintro ⟨x,p⟩
  obtain ⟨_,⟨y,q,rfl⟩,low⟩ := h.minimum ⟨_,x,p,rfl⟩
  exact ⟨y,q,fun z t => low _ ⟨z,t,rfl⟩⟩

/-- The two classes are parameterized by one set name each, w or f.
The second one uses the graph itself, with no chosen sequence of values. -/
def omitted (V : Relation U) (b : U → α) (hat : ℕ → U) (w : U) (t : α) :=
  ∃ x, (Mem V x w ∧ ¬∃ i, hat i = x) ∧ b x = t

def selected (V : Relation U) (b : U → α) (hat : ℕ → U) (Q : Declared.Order)
    (f : U) (P : ℕ → Prop) (t : α) :=
  ∃ x, (∃ i, P i ∧ Descent.inside standard Q.dom i ∧ Graph.Entry V f (hat i) x) ∧ b x = t

/-- For one root and all external predicates. The witnesses f and w
are fixed before P. No assumption that P is a set in V. -/
theorem transfer (Q : Declared.Order) (ext : Ext V) (birth : Birth V b)
    (num : Numerals V hat) (σ : ℕ → U) (ζ : ℕ → U → Prop)
    (h : (matrix Q).Real V (fun _ => True) σ ζ)
    (first : ∀ w, Mem V w (σ 0) → NumberSet V w → Past (omitted V b hat w)) :
    ∃ f w, Mem V f (σ 0) ∧ b f < b (σ 0) ∧ Graph.OnDomain V f w ∧
      (∀ i, ∃ y, Graph.Entry V f (hat i) y ∧ b y < b f) ∧
      ∀ P : ℕ → Prop, Past (selected V b hat Q f P) → (∃ i, P i) →
        ∃ j, P j ∧ ∀ i, P i → ¬Declared.padded standard Q.dom Q.rel i j := by
  have minW (w : U) (m : Mem V w (σ 0)) (n : NumberSet V w) (g : ℕ → U) (ng : Numerals V g) :
      Minima b (fun x => Mem V x w ∧ ¬∃ i, g i = x) := by
    rw [ng.unique num ext]
    exact Past.image (first w m n)
  obtain ⟨f,w,m,d,g,y,N,e,bd,r⟩ := read_matrix Q ext birth σ ζ h minW
  have ng : Numerals V g := ⟨N.zero,fun i => (N.succ i _).mpr rfl⟩
  obtain rfl := ng.unique num ext
  refine ⟨f,w,m,birth m,d,fun i => ⟨_,e i,bd i⟩,?_⟩
  intro P late non
  apply padded_minimum Q y (b := b) (fun i j l => birth (r i j l)) P non
  intro nonY
  obtain ⟨x,i,p,k,rfl⟩ := nonY
  obtain ⟨_,⟨v,⟨j,t,l,a⟩,rfl⟩,low⟩ := late.minimum ⟨_,y i,⟨i,p,k,e i⟩,rfl⟩
  refine ⟨v,⟨j,t,l,d.single (e j) a⟩,?_⟩
  rintro _ ⟨u,s,o,rfl⟩
  exact low _ ⟨y u,⟨u,s,o,e u⟩,rfl⟩

/-- A purely external corollary for ordinal-valued witnesses, with the
remaining root-production hypothesis stated for finite pure proofs. -/
theorem upper_of_roots (τ : Ordinal.{0})
    (produce : ∀ (Q : Declared.Order) (F : Set Formula), F.Finite → F ⊆ Source.theory →
      PureProof.Proves F (Source.guarded Q) →
      ∃ (X : Type) (W : Relation X) (b : X → Ordinal.{0}) (σ : ℕ → X),
        Ext W ∧ Birth W b ∧ b (σ 0) ≤ τ ∧
        (matrix Q).Real W (fun _ => True) σ (fun _ _ => False)) :
    Bare.pto Schema.KNamed ≤ τ := by
  apply Bare.pto_le
  intro Q pr
  obtain ⟨F,fin,sub,_,proof⟩ := PureProof.guarded Q pr
  obtain ⟨X,W,b,σ,ext,birth,bd,m⟩ := produce Q F fin sub proof
  obtain ⟨_,_,l,s⟩ := (ordinal_readback Q ext b birth σ _ m).1
  exact l.trans (s.le.trans bd)

#print axioms transfer
#print axioms upper_of_roots
end R4Logic
