import R5UpperTruthSyntax

/-! 用两张数值投影图把任意内部函数图编码成一个实数。 -/
set_option autoImplicit false
namespace R5UpperTruth
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth Formula
open R5AdmissibleModel R5AdmissibleSemantics
variable {U : Type} {V : Relation U} {w d l r E X g : U}

def Digit (V : Relation U) (l r X i x : U) :=
  ∃z, Mem V z X ∧ Graph.Entry V l z i ∧ Graph.Entry V r z x

def Trace (V : Relation U) (w l r E X : U) :=
  ∀i, Mem V i w → ∃x, Mem V x w ∧ Digit V l r X i x ∧
    (∀y, Mem V y w → Digit V l r X i y → x=y) ∧
    ∃j, Mem V j w ∧ ∃y, Mem V y w ∧ Check.Succ V i j ∧ Digit V l r X j y ∧ Graph.Entry V E y x

structure Pairing (V : Relation U) (w l r : U) : Prop where
  pack : ∀i, Mem V i w → ∀x, Mem V x w → ∃z, Mem V z w ∧ Graph.Entry V l z i ∧ Graph.Entry V r z x
  single : ∀z, Mem V z w → ∀i, Mem V i w → ∀x, Mem V x w → Graph.Entry V l z i → Graph.Entry V r z x →
    ∀j, Mem V j w → ∀y, Mem V y w → Graph.Entry V l z j → Graph.Entry V r z y → i=j ∧ x=y

theorem encode [Nonempty U] (H : Core V) (pair : Pairing V H.omega l r)
    (sub : Sub V d H.omega) (fall : Fall V H.omega d E g) :
    ∃X, Sub V X H.omega ∧ Trace V H.omega l r E X := by
  let w := H.omega
  obtain ⟨X,h⟩ := H.kp.separate w (P:=fun z => ∃i, Mem V i w ∧ ∃x, Mem V x w ∧
    Graph.Entry V l z i ∧ Graph.Entry V r z x ∧ Graph.Entry V g i x) (by kp_form)
  have read (i x) (mi : Mem V i w) (mx : Mem V x w) : Digit V l r X i x ↔ Graph.Entry V g i x := by
    constructor
    · rintro ⟨z,a,u,v⟩
      obtain ⟨mz,j,mj,y,my,c,e,t⟩ := (h _).mp a
      obtain ⟨rfl,rfl⟩ := pair.single z mz i mi x mx u v j mj y my c e
      exact t
    intro e
    obtain ⟨z,mz,u,v⟩ := pair.pack i mi x mx
    exact ⟨z,(h _).mpr ⟨mz,i,mi,x,mx,u,v,e⟩,u,v⟩
  refine ⟨X,fun _ m => ((h _).mp m).1,fun i mi => ?_⟩
  obtain ⟨x,gx,_⟩ := fall.1.2 _ mi
  obtain ⟨j,mj,s⟩ := H.least.1.2 _ mi
  obtain ⟨y,gy,_⟩ := fall.1.2 _ mj
  have mx := sub _ (fall.2.1 _ _ gx)
  have my := sub _ (fall.2.1 _ _ gy)
  exact ⟨x,mx,(read i x mi mx).mpr gx,fun y k a => fall.1.single gx ((read i y mi k).mp a),
    j,mj,y,my,s,(read j y mj my).mpr gy,fall.2.2 _ _ _ _ s gx gy⟩

section Transfer
variable {J : Type} {T : Relation J} (P : Passage V T)
include P

theorem digit_iff (l r X i x : U) : Digit V l r X i x ↔ Digit T (P.e l) (P.e r) (P.e X) (P.e i) (P.e x) :=
  P.exists_mem X fun _ => and_congr (P.entry _ _ _) (P.entry _ _ _)

theorem trace_iff (w l r E X : U) : Trace V w l r E X ↔
    Trace T (P.e w) (P.e l) (P.e r) (P.e E) (P.e X) := by
  unfold Trace
  apply P.forall_mem
  intro i
  apply P.exists_mem
  intro x
  apply and_congr (digit_iff P _ _ _ _ _)
  apply and_congr
  · apply P.forall_mem
    intro y
    exact imp_congr (digit_iff P _ _ _ _ _) P.e.injective.eq_iff.symm
  apply P.exists_mem
  intro j
  apply P.exists_mem
  intro y
  exact and_congr (P.succ _ _) (and_congr (digit_iff P _ _ _ _ _) (P.entry _ _ _))
end Transfer

namespace Frame
variable [Nonempty U] {L : Layer V} (A : Frame L)

def projects (l r : L.M) := ∀x y : A.B.model.N,
  (Graph.Entry (inL V) l.val x.val.val y.val.val ↔ A.B.model.pred Raw.fstIndex x y) ∧
  (Graph.Entry (inL V) r.val x.val.val y.val.val ↔ A.B.model.pred Raw.sndIndex x y)

theorem projections : ∃ l r, A.projects l r := by
  letI : Nonempty L.M := ⟨L.numObj⟩
  obtain ⟨l,_,p⟩ := program_graph A.B Raw.fstIndex
  obtain ⟨r,_,q⟩ := program_graph A.B Raw.sndIndex
  let P := window L A.Z
  exact ⟨l,r,fun x y => ⟨(P.entry l x.val y.val).symm.trans (p x y),
    (P.entry r x.val y.val).symm.trans (q x y)⟩⟩

theorem pairing {l r : L.M} (p : A.projects l r) : Pairing (inL V) L.H.natural l.val r.val := by
  letI := A.B.model.num
  obtain ⟨O,_⟩ := A.B.numeric.pa
  constructor
  · intro i mi x mx
    obtain ⟨i,rfl⟩ := (A.num_iff _).mp mi
    obtain ⟨x,rfl⟩ := (A.num_iff _).mp mx
    let z := O.pair i x
    exact ⟨z.val.val,z.property,(p z i).1.mpr ((O.fst_graph z i).mpr (O.left_pair _ _).symm),
      (p z x).2.mpr ((O.snd_graph z x).mpr (O.right_pair _ _).symm)⟩
  intro z mz i mi x mx a b j mj y my c e
  obtain ⟨z,rfl⟩ := (A.num_iff _).mp mz
  obtain ⟨i,rfl⟩ := (A.num_iff _).mp mi
  obtain ⟨x,rfl⟩ := (A.num_iff _).mp mx
  obtain ⟨j,rfl⟩ := (A.num_iff _).mp mj
  obtain ⟨y,rfl⟩ := (A.num_iff _).mp my
  have u := ((O.fst_graph _ _).mp ((p z i).1.mp a)).trans ((O.fst_graph _ _).mp ((p z j).1.mp c)).symm
  have v := ((O.snd_graph _ _).mp ((p z x).2.mp b)).trans ((O.snd_graph _ _).mp ((p z y).2.mp e)).symm
  rw [u,v]; exact ⟨rfl,rfl⟩

end Frame
end R5UpperTruth
