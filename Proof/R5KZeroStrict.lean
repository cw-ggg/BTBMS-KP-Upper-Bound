import R5KZeroGuard
import R5KZeroBand

/-! Transfer along the sum with internal arity as the primary key. -/
set_option autoImplicit false
namespace R5KZero
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Geo Second Raw Transfer
open OmegaY.PTO Gap Thin Reduct GapStudy.Separation
variable {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

theorem primary [LinearOrder N] [Zero N] {P : N → Prop} (h : Transfer standard W P)
    (R : RawModel W) {x y : N} (e : W (indexOf whole.index) x y) : R.left x ≤ R.left y := by
  let f := arr (.rel (indexOf whole.index) 0 1)
    (arr (.rel fstIndex 0 2) (arr (.rel fstIndex 1 3) (.neg (.rel lessIndex 3 2))))
  have t : ∀ ρ, f.Real standard (fun _ => False) ρ := by
    intro ρ
    simp only [f,real_arr,Fml.Real,standard_order,standard_less,Raw.standardModel.fst_graph]
    intro l a b
    rw [a,b]
    change ¬ (ρ 1).unpair.1 < (ρ 0).unpair.1
    rcases (show sum (ρ 0) (ρ 1) from l) with l|⟨l,_⟩
    · exact l.not_gt
    · exact not_lt.mpr l.le
  let ρ : ℕ → N := fun i => if i = 0 then x else if i = 1 then y else if i = 2 then R.left x else R.left y
  have v := h.truth f (by simp [f,arr,Fml.Pure]) t ρ
  simp only [f,real_arr,Fml.Real,R.fst_graph,R.less] at v
  exact not_lt.mp (v e rfl rfl)

theorem sum_of_slices [Nonempty N] (m : ModelOf numberTruth W D)
    (h : ∀ (R : Raw W) k, Induct D (slice R k)) :
    Induct D (W (indexOf whole.index)) := by
  intro Y hy step x
  obtain ⟨S,ord,z,s,pred⟩ := (Sentence.raw_of_truth m).raw
  obtain ⟨o,zero,R,eq⟩ := RawModel.of_raw S ord z s pred (m.ti_with hy)
  have d : Ad R.M Y := by rw [Ad,eq];exact Definable.predicate _ _
  have test : Ad R.M (fun k => ∃ i, ¬ Y (R.pair k i)) := by
    rw [R.p]
    exact R.M.ex (p:=fun k i => ¬Y (R.M.pair k i)) (fun u v => d.neg.subst (u.pair v))
  by_contra bad
  obtain ⟨k,⟨i,w⟩,least⟩ := R.M.least test ⟨R.left x,R.right x,by rwa [R.pair_unpair]⟩
  have part : Ad R.M (fun i => Y (R.pair k i)) := by
    rw [R.p];exact d.subst ((R.M.K k).pair R.M.idFn)
  apply w
  rw [Ad,eq] at part
  refine h R.toRaw k _ (m.closed hy part) ?_ i
  intro a ih
  apply step
  intro y l
  have u := primary (m.transfer Y) R l
  rw [R.left_pair] at u
  rcases lt_or_eq_of_le u with u|u
  · by_contra none
    exact u.not_ge (least (R.left y) ⟨R.right y,by rwa [R.pair_unpair]⟩)
  · have v : R.pair k (R.right y) = y := by rw [← u,R.pair_unpair]
    exact v ▸ ih (R.right y) (by unfold slice;rw [v];exact l)

theorem sum_induction [Nonempty N] (m : ModelOf numberTruth W D) (h : ∀ k, Single W D k) :
    Induct D (W (indexOf whole.index)) :=
  sum_of_slices m (fun R k => slice_induction m R k (h k))

/-- Positive one-band reflection in the true-arithmetic heads only. -/
def Reflection : Prop := ∀ {U : Type} [Nonempty U] {V : ℕ → U → U → Prop},
  Schema.Models V Schema.Marked → ∀ H : HeadData V,
    ModelOf numberTruth (Eliminate.relation H) (Reals V) →
      ∀ k, Single (Eliminate.relation H) (Reals V) k

theorem witness (f : Reflection) :
    ∃ T : Presentation, NoSearch T.index ∧ Bare.proves Schema.KNamed (Declared.ofFull T) ∧
      omegaType < T.otp := by
  have a : Arithmetic whole := by
    intro U _ V m H r
    obtain ⟨_,g⟩ := Bare.named H
    letI : Nonempty (Num V) := g.frame.sorts.num
    exact sum_induction r (f m H r)
  rw [← exact_type]
  exact guarded primitive a

theorem strict (f : Reflection) : omegaType < Bare.pto Schema.KNamed := by
  obtain ⟨T,_,p,l⟩ := witness f
  exact l.trans_le ((Declared.full_le T).trans (Bare.otp_le p))

#print axioms sum_induction
#print axioms witness
#print axioms strict
end R5KZero
