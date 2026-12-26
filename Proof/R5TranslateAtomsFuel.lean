import R5TranslateAtomsPrefix
import R5TranslateLeavesRange

/-! 数域的可定义性、标准燃料记录及非标准燃料的精确余项。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateAtoms
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse Truth
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5AdmissibleSemantics
open R5TranslateImp
open R5TranslateSymbols (P fuel)
open R5TranslateRows (add plus_step plus_zero)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
    [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
open R5TranslateLeaves (layer_pair pred_num num_pair below Large)

theorem yes (k x y t : N L) : R5UpperTruth.Yes fuel k x y t ↔ Machine.Yes R P k x y t := by
  simp only [Machine.Yes,pair_eq L R]; rfl

theorem low (k : N L) : Geo.Bin R.M (runs fuel k) := by
  intro x y p q
  apply R.M.ex (p:=fun i t => R5UpperTruth.Yes fuel k (x i) (y i) t)
  intro i t a c
  have d := Raw.admissible R (Raw.PR.id.left.rel Raw.PR.id.right P.fuel.ns)
  have f := d.subst (((R.M.K k).pair ((p.comp a).pair (q.comp a))).pair c)
  apply f.of_eq
  intro j
  rw [yes R,Machine.Yes,R.p]
  simp only [← R.p,R.left_pair,R.right_pair]

theorem numeral (k x y t : ℕ) : R5UpperTruth.Yes fuel (num R k) (num R x) (num R y) (num R t) ↔
    R5AdmissibleRoot.yes k x y t := by
  rw [yes R,← Machine.yes_std P,Machine.Yes,Machine.Yes]
  have hp := layer_pair R
  have m := pred_num R hp (Raw.PR.id.left.rel Raw.PR.id.right P.fuel.ns)
    (Nat.pair (Nat.pair k (Nat.pair x y)) t)
  rw [← num_pair R hp,← num_pair R hp,← num_pair R hp] at m
  let M := RawModel.standardModel
  change _ ↔ standard (indexOf P.fuel.code) (M.left (M.pair (M.pair k (M.pair x y)) t))
    (M.right (M.pair (M.pair k (M.pair x y)) t)) at m
  simpa only [R.left_pair,R.right_pair,M.left_pair,M.right_pair] using m

theorem dichotomy (k x y : ℕ) : runs fuel (num R k) (num R x) (num R y) ↔
    standard k x y ∨ ∃t, Large R t ∧ R5UpperTruth.Yes fuel (num R k) (num R x) (num R y) t := by
  constructor
  · rintro ⟨t,m⟩
    by_cases a : Large R t
    · exact .inr ⟨t,a,m⟩
    obtain ⟨i,h⟩ := not_forall.mp a
    have u : t<num R (i+1) := by rw [num,R.s,R.M.lt_next_iff]; exact le_of_not_gt h
    obtain ⟨n,rfl⟩ := below R _ u
    exact .inl ⟨n,(numeral R _ _ _ _).mp m⟩
  rintro (⟨n,h⟩|⟨n,_,h⟩)
  · exact ⟨num R n,(numeral R _ _ _ _).mpr h⟩
  exact ⟨n,h⟩

end
end R5TranslateAtoms
