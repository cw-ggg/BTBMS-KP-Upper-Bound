import R5KSeedSourceSorted

/-! 外部逐行域并、字典和及其严格前段。 -/
set_option autoImplicit false
noncomputable section
namespace R5KSeedSource
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration Geo OmegaY.PTO Gap
open Second Thin Reduct GapStudy.Separation R5KFullRoute Ordinal
open scoped Classical

theorem disj {X : Type} [Primcodable X] {p q : X → Prop} (u : ComputablePred p)
    (v : ComputablePred q) : ComputablePred (fun x => p x ∨ q x) := by
  apply Computable.computablePred
  apply (u.decide.cond (Computable.const true) v.decide).of_eq
  intro x
  by_cases e : p x <;> simp [e]

theorem cross {p q : ℕ → Prop} (u : ComputablePred p) (v : ComputablePred q) :
    ComputablePred (fun x : ℕ × ℕ => p x.1 ∧ q x.2) := by
  apply Computable.computablePred
  apply ((u.decide.comp Computable.fst).cond (v.decide.comp Computable.snd)
    (Computable.const false)).of_eq
  intro x
  by_cases e : p x.1 <;> simp [e]

structure Split (P Q : Declared.Order) (a : ℕ) : Prop where
  l : P.rel = lex
  r : Q.rel = lex
  low : ∀ i, inside P i → i.unpair.1 < a
  high : ∀ i, inside Q i → a ≤ i.unpair.1

namespace Split
variable {P Q : Declared.Order} {a : ℕ} (s : Split P Q a)
include s

theorem united (i : ℕ) : Descent.inside standard (either a P.dom Q.dom) i ↔ inside P i ∨ inside Q i := by
  rw [either_iff RawModel.standardModel]
  change (i.unpair.1 < Sentence.num Raw.standardModel a ∧ inside P i ∨
    ¬ i.unpair.1 < Sentence.num Raw.standardModel a ∧ inside Q i) ↔ _
  rw [Sentence.num_nat]
  exact ⟨fun h => h.imp And.right And.right,
    fun h => h.imp (fun p => ⟨s.low i p,p⟩) (fun q => ⟨(s.high i q).not_gt,q⟩)⟩

theorem front {i j : ℕ} (x : inside P i) (y : inside Q j) : standard lex i j :=
  (lex_iff RawModel.standardModel _ _).mpr (.inl ((s.low i x).trans_le (s.high j y)))

theorem back {i j : ℕ} (x : inside P i) (y : inside Q j) : ¬ standard lex j i :=
  fun h => ((s.low i x).trans_le (s.high j y)).not_ge (asc RawModel.standardModel _ _ h)

theorem dec_edges : ComputablePred (fun z : ℕ × ℕ =>
    Descent.restrict standard (either a P.dom Q.dom) lex z.1 z.2) := by
  apply (disj P.edge_dec (disj Q.edge_dec (cross P.domain_dec Q.domain_dec))).of_eq
  intro z
  simp only [Descent.restrict,s.l,s.r,s.united]
  constructor
  · rintro (⟨x,y,h⟩|⟨x,y,h⟩|⟨x,y⟩)
    · exact ⟨.inl x,.inl y,h⟩
    · exact ⟨.inr x,.inr y,h⟩
    exact ⟨.inl x,.inr y,s.front x y⟩
  rintro ⟨x|x,y|y,h⟩
  · exact .inl ⟨x,y,h⟩
  · exact .inr (.inr ⟨x,y⟩)
  · exact (s.back y x h).elim
  exact .inr (.inl ⟨x,y,h⟩)

abbrev rows (P Q : Declared.Order) (a : ℕ) := {i // Descent.inside standard (either a P.dom Q.dom) i}
abbrev ord (P Q : Declared.Order) (a : ℕ) (x y : rows P Q a) := standard lex x.val y.val

theorem iso_exists : Nonempty (Sum.Lex (Prior P) (Prior Q) ≃r ord P Q a) := by
  letI := P.wo
  letI := Q.wo
  have lp : Linear standard P.dom := by unfold Linear; rw [← s.l]; exact inferInstance
  have lq : Linear standard Q.dom := by unfold Linear; rw [← s.r]; exact inferInstance
  letI : IsStrictTotalOrder _ (ord P Q a) := linear_join RawModel.standardModel a lp lq
  let f : Row P ⊕ Row Q → rows P Q a := Sum.elim
    (fun x => ⟨x.val,(s.united _).mpr (.inl x.property)⟩)
    (fun y => ⟨y.val,(s.united _).mpr (.inr y.property)⟩)
  have mono (i j) (h : Sum.Lex (Prior P) (Prior Q) i j) : ord P Q a (f i) (f j) := by
    cases h with
    | inl h => unfold Prior at h; rw [s.l] at h; exact h
    | inr h => unfold Prior at h; rw [s.r] at h; exact h
    | sep x y => exact s.front x.property y.property
  refine ⟨RelIso.ofSurjective (RelEmbedding.ofMonotone f mono) ?_⟩
  intro x
  rcases (s.united _).mp x.property with h|h
  · exact ⟨.inl ⟨_,h⟩,rfl⟩
  exact ⟨.inr ⟨_,h⟩,rfl⟩

theorem combine (p : provable P) (q : provable Q) : ∃ Z : Declared.Order,
    Z.rel = lex ∧ SourceTree Z ∧ Z.otp = P.otp + Q.otp ∧
    ∀ i, inside Z i ↔ inside P i ∨ inside Q i := by
  letI := P.wo
  letI := Q.wo
  obtain ⟨f⟩ := s.iso_exists
  let Z : Declared.Order := ⟨either a P.dom Q.dom,lex,
    (disj P.domain_dec Q.domain_dec).of_eq (fun i => (s.united i).symm),s.dec_edges,
    f.symm.toRelEmbedding.isWellOrder⟩
  letI := Z.wo
  exact ⟨Z,rfl,source (join_proof p q s.l s.r a rfl rfl),
    (type_eq.mpr ⟨f.symm⟩).trans (type_sum_lex _ _),s.united⟩
end Split
end R5KSeedSource
