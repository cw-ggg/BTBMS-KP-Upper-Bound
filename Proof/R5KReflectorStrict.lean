import R5KReflectorCode

/-! 接到非标准长度的验收口。数词由程序图唯一确定。 -/
set_option autoImplicit false
namespace R5KReflector
open OneY.PairPTO.ACA Second Raw OmegaY.PTO Gap Thin Reduct GapStudy.Separation R5KZero

/-- 尚需在带标记模型内给出的几何与集合数据。 -/
def Supply : Prop := ∀ {U : Type} [Nonempty U] {V : ℕ → U → U → Prop},
  Schema.Models V Schema.Marked → ∀ H : HeadData V,
    ModelOf numberTruth (Eliminate.relation H) (Reals V) →
    ∀ [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Eliminate.relation H)) (k : Num V),
    (∀ n, k ≠ Sentence.num R.toRaw n) →
    ∃ (X : Type) (_ : LinearOrder X) (e : Num V ≃ X) (T : Key k X → X → X → Prop),
      Positive R.M e T ∧ Reals V (labels R e) ∧ Reals V (untrimmed R e T) ∧
      Induct (Reals V) (fun x y => e x < e y)

theorem same_num {N : Type} {W : ℕ → N → N → Prop} (A B : Raw W) (n : ℕ) :
    Sentence.num A n = Sentence.num B n := by
  have t : W (runIndex (.const n)) A.zero (Sentence.num B n) := by
    rw [Sentence.graph_const B n]
  rw [Sentence.graph_const A n] at t
  exact t

theorem nonstandard_of (supply : Supply) : Nonstandard := by
  intro U _ V m H r A k hk
  letI : Nonempty (Num V) := ⟨k⟩
  obtain ⟨P,h⟩ := r.existsSet
  obtain ⟨B,ord,z,s,pred⟩ := (Sentence.raw_of_truth r).raw
  obtain ⟨o,zero,R,_⟩ := RawModel.of_raw B ord z s pred (r.ti_with h)
  obtain ⟨X,_,e,T,p,l,u,w⟩ := supply m H r R k
    (fun n h => hk n (h.trans (same_num R.toRaw A n)))
  exact single_of_raw R e T r p l u w

theorem strict_of (supply : Supply) : omegaType < Bare.pto Schema.KNamed :=
  strict_nonstandard (nonstandard_of supply)

#print axioms nonstandard_of
#print axioms strict_of
end R5KReflector
