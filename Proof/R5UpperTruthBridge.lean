import R5UpperTruthTape

/-! 与原数域、原实数和 Descent.Path 直接相接，不要求路径或头是标准的。 -/
set_option autoImplicit false
namespace R5UpperTruth
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} {A : Frame L} {E : L.M}

abbrev N (L : Layer V) := Num L.source
abbrev test (L : Layer V) := Eliminate.relation L.original
abbrev kit (L : Layer V) := BareRun.kit (BareRun.canonical L.original)

theorem successor (i j : N L) (s : test L Raw.succIndex i j) : Check.Succ (inL V) i.val j.val := by
  let H := L.original
  let P := BareRun.canonical H
  have e : j=(BareNumbers.numbers H).S i := (BareRun.structureOf P).succ_graph i j |>.mp
    ((BareRun.correct P _ i j).mp s)
  have old := ((BareNumbers.numbers H).succ_spec i j).mpr e
  intro t
  constructor
  · intro m
    exact ((old ⟨t,H.closed (H.num_old j) m⟩).mp m).imp_right (congrArg Subtype.val)
  rintro (m|rfl)
  · exact (old ⟨t,H.closed (H.num_old i) m⟩).mpr (.inl m)
  exact (old _).mpr (.inr rfl)

namespace Frame
variable (A)

theorem original (k : ℕ) (x y : N L) :
    A.B.model.pred k ((L.nums A.Z).symm x) ((L.nums A.Z).symm y) ↔ test L k x y := by
  have p := (L.programs A.marked A.B).rel k ((L.nums A.Z).symm x) ((L.nums A.Z).symm y)
  exact p.trans (L.numbers_iso.rel k x y).symm

namespace Context
variable {A} (K : A.Context E)

theorem at_digit {X : Obj V} (m : RealObj L.source X) (i x : N L) :
    Descent.At (test L) (Reduct.read L.source X) i x ↔
      Digit (inL V) K.l.val K.r.val X i.val x.val := by
  have h (z : N L) := K.proj ((L.nums A.Z).symm z)
  constructor
  · rintro ⟨z,a,b,c⟩
    exact ⟨z.val,a,(h z _).1.mpr ((A.original _ z i).mpr b),
      (h z _).2.mpr ((A.original _ z x).mpr c)⟩
  rintro ⟨z,a,b,c⟩
  let t : N L := ⟨z,m z a⟩
  exact ⟨t,a,(A.original _ t i).mp ((h t ((L.nums A.Z).symm i)).1.mp b),
    (A.original _ t x).mp ((h t ((L.nums A.Z).symm x)).2.mp c)⟩

/-- 此处只需肯定边读回。 -/
theorem trace_of_path {edge : N L → N L → Prop} {X : N L → Prop} (r : Reals L.source X)
    (path : Descent.Path (test L) edge X)
    (pos : ∀y x, edge y x → Graph.Entry (inL V) E.val y.val x.val) :
    ∃b, Mem (inL V) b A.B.D.val ∧ K.Describes b := by
  obtain ⟨b,m,rfl⟩ := r
  refine ⟨b,(A.shared _).mpr m,?_⟩
  intro i mi
  let z : N L := ⟨i,mi⟩
  obtain ⟨x,h,one,j,y,s,k,e⟩ := path z
  refine ⟨x.val,x.property,(K.at_digit m z x).mp h,?_,j.val,j.property,y.val,y.property,
    successor z j s,(K.at_digit m j y).mp k,pos y x e⟩
  intro a ma t
  exact congrArg Subtype.val (one ⟨a,ma⟩ ((K.at_digit m z ⟨a,ma⟩).mpr t))

theorem no_path {edge : N L → N L → Prop} (pr : K.Proof)
    (pos : ∀y x, edge y x → Graph.Entry (inL V) E.val y.val x.val) :
    ¬∃X, Reals L.source X ∧ Descent.Path (test L) edge X := by
  rintro ⟨X,m,path⟩
  exact K.no_trace pr (K.trace_of_path m path pos)

end Context
end Frame
end
end R5UpperTruth
