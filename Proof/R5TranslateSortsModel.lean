import R5TranslateSortsPair
import R5TranslateSymbols

/-! 把三个原域嵌入实际满足表的载体，守卫允许域重叠。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5TranslateSorts
open GapStudy GapStudy.ThreeSort OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open R5AdmissibleModel R5AdmissibleSemantics R5UpperKB R5TranslateEnd
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} (F : R5UpperTruth.Frame L)

abbrev actualRel := onC F (E L)

def injN (x : F.B.model.N) : Tagged.dom (actualRel F) 0 := ⟨⟨_,F.inside x.val⟩,x.property⟩
def injR (x : F.B.model.R) : Tagged.dom (actualRel F) 1 := ⟨⟨_,F.inside x.val⟩,x.property⟩
def injF (x : F.B.model.F) : Tagged.dom (actualRel F) 2 :=
  ⟨⟨_,F.inside x.val⟩,(F.fam_iff _).mpr ⟨x,rfl⟩⟩

theorem ontoN : Function.Surjective (injN F) := by
  rintro ⟨x,h⟩
  obtain ⟨y,e⟩ := (F.num_iff _).mp h
  exact ⟨y,Subtype.ext (Subtype.ext e)⟩

theorem ontoR : Function.Surjective (injR F) := by
  rintro ⟨x,h⟩
  obtain ⟨y,e⟩ := (F.real_iff _).mp h
  exact ⟨y,Subtype.ext (Subtype.ext e)⟩

theorem ontoF : Function.Surjective (injF F) := by
  rintro ⟨x,h⟩
  obtain ⟨y,e⟩ := (F.fam_iff _).mp h
  exact ⟨y,Subtype.ext (Subtype.ext e)⟩

theorem sortedC : Tagged.Sorted (actualRel F) := by
  refine ⟨F.B.model.num.map (injN F), F.B.model.real.map (injR F), F.B.model.fam.map (injF F),?_,?_⟩
  · intro x y h
    obtain ⟨r,rfl⟩ := ontoR F x
    obtain ⟨s,rfl⟩ := ontoR F y
    exact congrArg (injR F) (F.B.model.real_ext fun i => h (injN F i))
  intro x y h
  obtain ⟨r,rfl⟩ := ontoF F x
  obtain ⟨s,rfl⟩ := ontoF F y
  exact congrArg (injF F) (F.B.model.fam_ext fun i => h (injR F i))

def iso : Iso F.B.model (Tagged.model (sortedC F)) where
  n := Equiv.ofBijective (injN F) ⟨fun _ _ e => Subtype.ext (Subtype.ext
    (congrArg (fun z => z.val.val) e)),ontoN F⟩
  r := Equiv.ofBijective (injR F) ⟨fun _ _ e => Subtype.ext (Subtype.ext
    (congrArg (fun z => z.val.val) e)),ontoR F⟩
  f := Equiv.ofBijective (injF F) ⟨fun _ _ e => Subtype.ext (Subtype.ext
    (congrArg (fun z => z.val.val) e)),ontoF F⟩
  rel := by
    intro k x y
    change labels F (E L) (5+k) x.val.val y.val.val ↔ _
    rw [Nat.add_comm]
    exact (show _ ↔ E L k (L.nums F.Z x) (L.nums F.Z y) by
      constructor
      · rintro ⟨u,v,a,b,h⟩
        rwa [← show u = L.nums F.Z x from Subtype.ext a,
          ← show v = L.nums F.Z y from Subtype.ext b]
      exact fun h => ⟨_,_,rfl,rfl,h⟩).trans (F.original _ _ _).symm
  low := fun _ _ => Iff.rfl
  high := fun _ _ => Iff.rfl

theorem shape_true (p : Formula) (s : R5UpperChecker.shape p) :
    Valid (actualRel F) (fun _ => True) p := by
  letI : Nonempty F.C := ⟨⟨_,F.inside L.numObj⟩⟩
  exact (Tagged.shape_iff ⟨fun _ => False,trivial⟩).mpr (sortedC F) p
    ((R5UpperChecker.shape_iff _).mp s)

def weaker : Full := .neg (.and (.low (.and (.eq 0 0) (.rel Raw.succIndex 0 1))) (.neg conclusion))

variable [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))

include R in
theorem order_true : Valid (actualRel F) (fun _ => True) (Tagged.statement weaker) := by
  letI : Nonempty L.M := ⟨L.numObj⟩
  apply (Tagged.statement_iff (sortedC F) ⟨fun _ => False,trivial⟩ _).mpr
  apply ((iso F).valid _).mpr
  intro ρ
  rintro ⟨⟨_,s⟩,bad⟩
  apply bad
  apply order_at F.B.ground ⟨F.W,allR F.B,fun x => x.property,F.full⟩
  intro eq
  have e := (F.original _ (L.nums F.Z (ρ.n 0)) (L.nums F.Z (ρ.n 1))).mp s
  rw [eq] at e
  have a := (R.succ_graph _ _).mp e
  rw [R.s] at a
  exact (R.M.lt_next _).ne a

end
end R5TranslateSorts
