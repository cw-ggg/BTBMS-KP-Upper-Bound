import R5KReflectorStrict
import R5KPointsBand
import R5KLabelTable
import R5KDecodeReplay

/-! 在同一带标记模型内接合阶段序、截段枚举、正图与两份实数码。 -/
set_option autoImplicit false
namespace R5KStrictFinal
open OneY.PairPTO.ACA Second OmegaY.PTO Gap Thin Reduct GapStudy.Separation
open R5KReflector R5KDecode

/-- 每个内部键长各取一份表。这里不需要 k 非标准。 -/
theorem tables {U : Type} [Nonempty U] {V : ℕ → U → U → Prop}
    (m : Schema.Models V Schema.Marked) (H : HeadData V)
    (r : ModelOf numberTruth (Eliminate.relation H) (Reals V))
    [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Eliminate.relation H)) (k : Num V) :
    ∃ (Y : Type) (_ : LinearOrder Y) (e : Num V ≃ Y) (S : Key k Y → Y → Y → Prop),
      Positive R.M e S ∧ Reals V (labels R e) ∧ Reals V (untrimmed R e S) ∧
      Induct (Reals V) (fun x y => e x < e y) := by
  obtain ⟨D⟩ := R5KVector.marked m H k
  obtain ⟨g,p,u,b⟩ := R5KPoints.band m H k D
  have lo : Mem V H.omega p := R5KDecode.omega_eq D ▸ b.start
  obtain ⟨E,h,ord,e,c⟩ := R5KLabel.marked m H lo b.lt b.bound
  letI := ord
  exact ⟨X V E,ord,e,T D E g,R5KDecode.positive R D r c b h,c.labels R D.C.kp,
    c.untrimmed R D b.bound h g,c.induct D.C.kp⟩

theorem supply : Supply := by
  intro U _ V m H r o z R k _
  exact tables m H r R k

theorem reflection : R5KZero.Reflection := by
  intro U _ V m H r k
  letI : Nonempty (Num V) := ⟨k⟩
  obtain ⟨P,h⟩ := r.existsSet
  obtain ⟨B,ord,z,s,pred⟩ := (Sentence.raw_of_truth r).raw
  obtain ⟨o,zero,R,_⟩ := RawModel.of_raw B ord z s pred (r.ti_with h)
  obtain ⟨Y,_,e,S,p,l,u,w⟩ := tables m H r R k
  exact single_of_raw R e S r p l u w

open OneY.PairPTO OneY.PairPTO.Calibration in
/-- 真算术已消去。一个无搜索呈示的序型就严格超过整个 omegaType。 -/
theorem witness : ∃ A : Presentation, NoSearch A.index ∧
    Bare.proves Schema.KNamed (Declared.ofFull A) ∧ omegaType < A.otp :=
  R5KZero.witness reflection

theorem strict : omegaType < Bare.pto Schema.KNamed :=
  R5KReflector.strict_of supply

#print axioms strict
end R5KStrictFinal
