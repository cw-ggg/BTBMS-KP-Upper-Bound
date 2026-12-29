import R5KHostAddressSum
import R5KUniformSourceMachine

/-! 保留保护程序的实际比较关系。protect 由 R5KZeroGuard.guarded 改写，沿用
OneYTruth.BareGap.Guard (Phyrion1343/WO-PTO-Lean, Apache-2.0) 的算术保护。 -/
set_option autoImplicit false
noncomputable section
namespace R5KHostAddress
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Thin Reduct GapStudy.Separation R5KZero
open scoped Classical
variable {B : Presentation}

structure Seal (B T : Presentation) : Prop where
  plain : NoSearch T.index
  proof : R5KFullRoute.provable (Declared.ofFull T)
  growth : B.otp < T.otp
  actual : ∃ P : Raw.Pred, T.lt = Raw.compare B P RawModel.standardModel

theorem protect {A : Presentation} (ns : NoSearch A.index) (d : Arithmetic A) :
    ∃ T, Seal A T := by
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
  refine ⟨T,hc,(Schema.same_wo _).mpr ?_,Geo.GuardKB.strict_type _ _ _ _ full, P,rfl⟩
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

open Ordinal R5KFairOrdinary
open scoped Ordinal

variable {T : Presentation}

def Seal.chart (s : Seal B T) : Chart T.lt (width B.otp) :=
  s.actual.choose_spec.symm ▸ direct B s.actual.choose

theorem Seal.cap (s : Seal B T) (l : ω ≤ B.otp) : T.otp < epsilonAbove B.otp := by
  have w := epsilonAbove_lt B.otp
  exact (s.chart.le T.wo).trans_lt (closed (epsilonAbove_fixed _) (l.trans_lt w) w)

theorem beginning : ∃ T, Seal R5KZero.whole T := by
  apply protect R5KZero.primitive
  intro U _ V m H r
  obtain ⟨_,g⟩ := Bare.named H
  letI : Nonempty (Num V) := g.frame.sorts.num
  exact sum_induction r (R5KStrictFinal.reflection m H r)

theorem full_type (T : Presentation) : (Declared.ofFull T).full.otp = T.otp := by
  letI := (Declared.ofFull T).full.wo
  letI := T.wo
  have e : Declared.padded standard none (indexOf T.index) = T.lt := by
    funext x y
    simp [Declared.padded,Descent.inside,standard_order]
  exact type_eq.mpr ⟨⟨Equiv.refl _,fun {x y} => by change T.lt x y ↔ Declared.padded standard none (indexOf T.index) x y; rw [e]⟩⟩

end R5KHostAddress
