import R4LogicRead

/-! From a proof in the named theory to a closed ordinary derivation with
one unbounded existential over the pure membership matrix. -/
namespace R4Logic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Reduct Formula Function
open R3Logic

variable {U : Type} {V : Relation U} (Q : Declared.Order)

noncomputable def matrix : Formula := (Small.small_root Q).choose

theorem bounded_matrix : Matrix true (matrix Q) := (Small.small_root Q).choose_spec.1

theorem matrix_real (σ : ℕ → U) (ζ : ℕ → U → Prop) :
    (matrix Q).Real V (fun _ => True) σ ζ ↔ root V Q (σ 0) :=
  (Small.small_root Q).choose_spec.2.2 U V σ ζ

noncomputable def sentence : Formula := .ex 0 (matrix Q)

theorem sentence_closed (s : Bool) (i : ℕ) : ¬(sentence Q).free s i := by
  cases s with
  | false =>
    rintro ⟨n,h⟩
    exact n rfl (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((Small.small_root Q).choose_spec.2.1 i h)))
  | true =>
    have no_set (p : Formula) (h : p.firstOrder) : ¬p.free true i := by
      induction p <;> simp_all [firstOrder,free]
    exact no_set _ (bounded_matrix Q).first

theorem sentence_real (σ : ℕ → U) (ζ : ℕ → U → Prop) :
    (sentence Q).Real V (fun _ => True) σ ζ ↔ ∃ z, root V Q z := by
  simp only [sentence,Real,matrix_real,update_self]

/-- W, its tags and the head are eliminated here. No condition on V's
other relations and no external well-foundedness of the model are used. -/
theorem root_model [Nonempty U] (M : Schema.Models V Schema.K)
    (pr : Bare.proves Schema.KNamed Q) : ∃ z, root V Q z := by
  obtain ⟨W,h,J,z,A,B,f,m,a,b,d,add,mul,g,r⟩ := packed M Q pr
  have N := internal J
  have R : root W Q z := by
    refine ⟨_,m,_,a,_,b,_,d,number_set J,is_table J add,is_table J mul,g,
      _,N.mem _,N.zero,is_equations J add mul,?_⟩
    simp only [N.all_iff,N.edge_iff (read_table add) (read_table mul),rises_iff]
    intro i j l
    obtain ⟨y,s,_⟩ := g.2 _ (N.mem i)
    obtain ⟨u,t,_⟩ := g.2 _ (N.mem j)
    refine ⟨y,s,u,t,?_⟩
    rw [← h]
    exact r i j l y u s t
  let σ := fun _ : ℕ => z
  let ζ := fun _ : ℕ => fun _ : U => False
  refine ⟨z,(matrix_real Q σ ζ).mp ?_⟩
  exact (pure_same h (bounded_matrix Q) σ ζ ζ _ _).mpr ((matrix_real Q σ ζ).mpr R)

/-- The base calculus has no nonlogical axioms. Every assumption is
listed in Γ. This also applies to a first-order re-presentation of K. -/
theorem derive {Γ : Set Formula} (first : ∀ p ∈ Γ, p.firstOrder)
    (models : ∀ {Y : Type} [Nonempty Y] {W : Relation Y},
      Schema.Models W Γ → Schema.Models W Schema.K)
    (pr : Bare.proves Schema.KNamed Q) :
    Calibration.Derives (Readback.thin ∅) Γ (sentence Q) := by
  apply complete
  intro Y _ W D non _ hyp
  apply (Defined.pure_valid non (show (sentence Q).firstOrder from (bounded_matrix Q).first)).mpr
  have M : Schema.Models W Γ := fun p h => (Defined.pure_valid non (first p h)).mp (hyp _ h)
  exact fun σ ζ _ => (sentence_real Q σ ζ).mpr (root_model Q (models M) pr)

theorem root_proof (pr : Bare.proves Schema.KNamed Q) :
    Calibration.Derives (Readback.thin ∅) Schema.K (sentence Q) :=
  derive Q (fun _ h => Schema.k_first h) (fun h => h) pr

#print axioms sentence_closed
#print axioms root_model
#print axioms root_proof
end R4Logic
