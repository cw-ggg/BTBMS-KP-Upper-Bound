import R5TruthSchemeLayout
import R5UpperKBTruth

/-! 叶类与证明头、当前边图、常量槽布局均无关。 -/
set_option autoImplicit false
namespace R5TruthScheme
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open Parse R5AdmissibleSemantics R5AdmissibleModel R5UpperTruth

def extra : R5UpperKB.Leaves := fun {_} _ {W} _ _ n f =>
  Induction (inL W) n f ∨ ∃i j, Number (inL W) n f i j

theorem leaf_sound : R5UpperKB.LeafSound extra := by
  intro X _ W A F G J n f h _
  letI : Nonempty (Obj W) := ⟨J.v⟩
  rcases h with h|⟨_,_,h⟩
  · exact induction_true A.H.innerCore F.row h
  exact number_true A.H.innerCore F.row h

variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} {A : Frame L} {E : L.M}

theorem has_extra (J : A.Context E) : ∃f, extra L A J.n f ∧ Well (inL V) f J.n ∧
    TrueLine (inL V) A.c A.d A.t J.v J.n f := by
  obtain ⟨f,h,w⟩ := has_number J
  have e : extra L A J.n f := .inr ⟨_,_,h⟩
  exact ⟨f,e,w,leaf_sound L A E J J.n f e w⟩

/-- 对任意实际时钟参数与边图，可在兼容原末句的前缀中产生读历史的递归叶。 -/
theorem has_rec (A : Frame L) (I R : A.B.model.F) (E : L.M) :
    ∃D : Display A, D.I=I ∧ D.E=R ∧ ∃K : Layout D E, ∃f,
      RecAt A K.J.v K.J.n f ∧ Well (inL V) f K.J.n ∧
      TrueLine (inL V) A.c A.d A.t K.J.v K.J.n f := by
  obtain ⟨D,a,b⟩ := display A I R
  obtain ⟨K⟩ := layout D E
  exact ⟨D,a,b,K,K.history⟩

def localLeaves (J : A.Context E) (n f : Obj V) := J.Leaf n f ∨ extra L A n f ∨ RecLine J n f

theorem checked_sound (J : A.Context E) {P : Tape (Obj V)} {i n f : Obj V}
    (p : P.Checked (inL V) L.H.natural (localLeaves J)) (h : P.At (inL V) L.H.natural i n f) :
    TrueLine (inL V) A.c A.d A.t J.v n f := by
  letI : Nonempty (Obj V) := ⟨J.v⟩
  refine R5AdmissibleSemantics.sound L.H.innerCore A.row p ?_ h
  rintro n f (b|u|r) w
  · exact J.leaf b w
  · exact leaf_sound L A E J n f u w
  exact rec_true J r

end R5TruthScheme
