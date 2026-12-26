import KPLevels.KNamed

/- The graph part of strict-bound.md, 丁 §7.0. This uses semantic program
   tests in a named expansion. Arithmetic certificates are a separate step. -/
namespace QBLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OldInduction (old)
variable {U : Type} {V : ℕ → U → U → Prop}

private theorem two (H : HeadData V) (z x y : Old V) :
    Graph.Double (part V) z x y ↔ Graph.Double V z.val x.val y.val := by
  constructor
  · intro h t
    constructor
    · intro a
      have b := (h ⟨t,H.closed z.property a⟩).mp a
      exact b.imp (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl | rfl)
      · exact (h x).mpr (.inl rfl)
      · exact (h y).mpr (.inr rfl)
  · intro h t
    exact (h t.val).trans (or_congr Subtype.val_inj Subtype.val_inj)

private theorem entry (H : HeadData V) (g x y : Old V) :
    Graph.Entry (part V) g x y ↔ Graph.Entry V g.val x.val y.val := by
  constructor
  · rintro ⟨z,a,s,d,b,c,e⟩
    exact ⟨z.val,a,s.val,d.val,(two H s x x).mp b,(two H d x y).mp c,(two H z s d).mp e⟩
  · rintro ⟨z,a,s,d,b,c,e⟩
    let Z : Old V := ⟨z,H.closed g.property a⟩
    let S : Old V := ⟨s,H.closed Z.property ((e _).mpr (.inl rfl))⟩
    let D : Old V := ⟨d,H.closed Z.property ((e _).mpr (.inr rfl))⟩
    exact ⟨Z,a,S,D,(two H S x x).mpr b,(two H D x y).mpr c,(two H Z S D).mpr e⟩

/-- A clean ambient function whose values respect every internal padded edge. -/
def Ranked (H : HeadData V) (Q : Declared.Order) : Prop :=
  ∃ f : U, Graph.OnDomain V f H.omega ∧
    ∀ i j : Reduct.Num V, Declared.padded (Eliminate.relation H) Q.dom Q.rel i j →
      ∀ y z, Graph.Entry V f i.val y → Graph.Entry V f j.val z → Mem V y z

theorem fromHead [Nonempty U] (M : KP V) (H : HeadData V) (Q : Declared.Order)
    (h : Bare.Holds H Q) : Ranked H Q := by
  letI := GapStudy.Joint.Old.numbers H
  have m := Bare.Reglue.arithmetic H
  have mi := Readback.minima m (Declared.induction m h.2)
  obtain ⟨g,b,total,eqn⟩ := RankTransfer.rank H _ _ (RankTransfer.reads H Q.dom Q.rel) mi
  obtain ⟨f,clean,read⟩ := M.clean H.omega b.val g.val
  have extract (i : Reduct.Num V) (y : U) (a : Graph.Entry V f i.val y) :
      ∃ Y : Old V, Y.val = y ∧ Graph.Entry (part V) g (old H i) Y := by
    obtain ⟨_,hy,t⟩ := (read _ _).mp a
    let Y : Old V := ⟨y,H.closed b.property hy⟩
    exact ⟨Y,rfl,(entry H g (old H i) Y).mpr t⟩
  refine ⟨f,⟨clean,?_⟩,?_⟩
  · intro x hx
    let i : Reduct.Num V := ⟨x,(H.numbers x).mpr hx⟩
    obtain ⟨y,hy,t⟩ := total i
    refine ⟨y.val,(read _ _).mpr ⟨hx,hy,(entry H g (old H i) y).mp t⟩,?_⟩
    intro z hz
    obtain ⟨Z,rfl,u⟩ := extract i z hz
    exact congrArg Subtype.val (Image.ext H.model fun v =>
      (eqn i Z u v).trans (eqn i y t v).symm)
  · intro i j l y z a c
    obtain ⟨Y,rfl,u⟩ := extract i y a
    obtain ⟨Z,rfl,v⟩ := extract j z c
    exact (eqn j Z v Y).mpr ⟨i,l,u⟩

theorem fromProof [Nonempty U] (M : Schema.Models V Schema.K) (Q : Declared.Order)
    (pr : Bare.proves Schema.KNamed Q) :
    ∃ W : ℕ → U → U → Prop, Mem V = Mem W ∧ ∃ H : HeadData W, Ranked H Q := by
  obtain ⟨W,e,m⟩ := Schema.name_K M
  obtain ⟨B,t⟩ := Schema.head_of_named m
  have h := (Bare.proof_iff (fun _ a => Schema.named_first a) Q).mp pr W m
  rw [t] at h
  exact ⟨B.target,e.trans (congrArg Mem t),B.lifted,
    fromHead (B.H.kp.retag _ _ _) B.lifted Q ((Bare.valid_wo B.lifted Q).mp h)⟩

#print axioms fromProof
end QBLogic
