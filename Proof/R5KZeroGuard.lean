import KPLevels.KLower
import OneYTruth.BareGap.Guard
import Carry.OpenRoot

/-! Rooted arithmetic guard over the marked theory of K. Adapted from
OneYTruth.BareGap.Guard, Phyrion1343/WO-PTO-Lean, Apache-2.0. -/
set_option autoImplicit false
namespace R5KZero
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Thin Reduct GapStudy.Separation
open scoped Classical
variable {A : Presentation}

def Arithmetic (A : Presentation) :=
  ∀ {U : Type} [Nonempty U] {V : ℕ → U → U → Prop}, Schema.Models V Schema.Marked →
    ∀ H : HeadData V, ModelOf numberTruth (Eliminate.relation H) (Reals V) →
      Induct (Reals V) (Eliminate.relation H (indexOf A.index))

theorem finite_facts (d : Arithmetic A) :
    ∃ s : Set Formula, s.Finite ∧ s ⊆ numberTruth ∧
      Derives (Readback.thin ∅) (Schema.Marked ∪ Bare.ax '' s) (Bare.ax (wo A.index)) := by
  have pure : ∀ p ∈ Schema.Marked ∪ Bare.ax '' numberTruth, Formula.firstOrder p := by
    rintro _ (a|⟨p,_,rfl⟩)
    · exact Schema.marked_first a
    · exact Bare.ax_pure p
  have proof := (Schema.proof pure (Bare.ax_pure (wo A.index))).mpr (by
    intro U _ V hyp
    have m : Schema.Models V Schema.Marked := fun p h => hyp p (.inl h)
    obtain ⟨M,_⟩ := (Bare.plus_models 1).mp (Schema.blocks m 0)
    let H := M.toHeadData
    obtain ⟨_,g⟩ := Bare.named H
    have h : ModelOf paBase (Eliminate.relation H) (Reals V) := by
      rw [← Eliminate.tests_eq]; exact g.frame.aca
    apply (Bare.valid_translation H _).mpr
    apply induction_valid
    apply d m H
    refine ⟨h.existsSet,?_⟩
    intro p b
    cases b with
    | number b => exact (Bare.valid_translation H _).mp (hyp _ (.inr ⟨_,b,rfl⟩))
    | induction => exact h.base _ .induction
    | comp a b => exact h.base _ (.comp a b))
  obtain ⟨F,f,u,p⟩ := Derives.support proof
  let G := F ∩ (Bare.ax '' numberTruth)
  have e : ∀ z : G, ∃ q, numberTruth q ∧ Bare.ax q = z.val := fun z => z.property.2
  choose q h using e
  letI : Finite G := f.inter_of_left _
  refine ⟨Set.range q,Set.finite_range _,?_,p.mono ?_⟩
  · rintro _ ⟨z,rfl⟩
    exact (h z).1
  intro z hz
  rcases u hz with a|a
  · exact .inl a
  let y : G := ⟨z,hz,a⟩
  exact .inr ⟨_,⟨y,rfl⟩,(h y).2⟩

theorem guarded (ns : NoSearch A.index) (d : Arithmetic A) :
    ∃ T : Presentation, NoSearch T.index ∧ Bare.proves Schema.KNamed (Declared.ofFull T) ∧
      A.otp < T.otp := by
  obtain ⟨s,fin,u,pr⟩ := finite_facts d
  obtain ⟨Q,p,⟨g,t⟩,r⟩ := Raw.finite_check Raw.certified_relation s fin Raw.PR.id
  let P : Raw.Pred := fun R x => Q R (R.pair x R.zero)
  have test : Raw.PRPred P := p.pre (Raw.PR.id.pair Raw.PR.zero)
  have facts : Raw.AllFacts s standard := fun _ h => (u h).2
  have full := Raw.compare_contains (P:=P) A ⟨g,fun x m => t x _ m facts⟩
  obtain ⟨c,hc,run,eq⟩ := Raw.compare_code A ns test
  let S := RawModel.standardModel
  letI : IsWellOrder Nat (Geo.GuardKB.Lt (Raw.active A P S) (Raw.len S) (Raw.digit S)) :=
    Raw.standard_wellorder A ns test
  let T : Presentation := ⟨c,Raw.compare A P S,run,Raw.standard_wellorder A ns test⟩
  refine ⟨T,hc,(Schema.same_wo _).mpr ?_,Geo.GuardKB.strict_type _ _ _ _ full⟩
  apply (Bare.proof_iff (fun _ h => Schema.marked_first h) _).mpr
  intro U _ V hyp
  obtain ⟨M,_⟩ := (Bare.plus_models 1).mp (Schema.blocks hyp 0)
  let H := M.toHeadData
  apply (Bare.valid_wo H _).mpr
  let W := Eliminate.relation H
  let D := Reals V
  obtain ⟨K,k⟩ := Bare.named H
  letI : Nonempty (Num V) := k.frame.sorts.num
  have m : ModelOf paBase W D := by
    unfold W D
    rw [← Eliminate.tests_eq]
    exact k.frame.aca
  obtain ⟨O,order,z,succ,pred,_⟩ := m.pa
  obtain ⟨X,hx⟩ := m.existsSet
  obtain ⟨l,zero,R,_⟩ := RawModel.of_raw O order z succ pred (m.ti_with hx)
  have lin : IsStrictTotalOrder (Num V) (W (indexOf c)) := by
    rw [eq R]
    exact Geo.GuardKB.internal_strict (Raw.admissible R (Raw.active_pr A ns test))
      (Raw.len_fn R) (fun f b => Raw.digit_fn R f b)
  refine ⟨{ irrefl := fun x => lin.irrefl x.val
            trans := fun x y z => lin.trans x.val y.val z.val
            trichotomous := fun x y a b => Subtype.ext (lin.trichotomous x.val y.val a b) },?_⟩
  suffices Induct D (W (indexOf c)) from
    fun Y hy prog x _ => this Y hy (fun i ih => prog i trivial fun j _ h => ih j h) x
  intro Y hy prog
  obtain ⟨l',zero',B,hB⟩ := RawModel.of_raw O order z succ pred (m.ti_with hy)
  have tB : Geo.TI B.M (W (indexOf c)) := by
    rw [eq B]
    apply Raw.compare_ti A ns test
    rintro ⟨f,_,path⟩
    have all : Raw.AllFacts s W := by
      apply r B f B.zero
      intro k
      obtain ⟨x,q,b,a⟩ := path k
      exact ⟨x,b,a,q⟩
    have good : ∀ p ∈ s, Valid W D p := by
      intro p mem ρ η _
      exact (p.forget_real (u mem).1 W D (fun _ => False) ρ η).mpr (all p mem ρ)
    have val : Valid W D (wo A.index) := (Bare.valid_translation H _).mp
      (sound pr (fun _ mem => False.elim mem) (by
        rintro φ (a|⟨φ,mem,rfl⟩)
        · exact hyp φ a
        exact (Bare.valid_translation H φ).mpr (good φ mem)))
    have ind := (real_inductionOn _ _ _).mp
      (val (fun _ => O.zero) (fun _ => Y) (fun _ => hy))
    intro Z hz
    rw [Geo.Ad,hB] at hz
    exact ind Z (m.closed hy hz)
  have y : Geo.Ad B.M Y := by
    rw [Geo.Ad,hB]
    exact Definable.predicate W Y
  exact tB Y y prog

#print axioms guarded
end R5KZero
