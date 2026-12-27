import R5AdmissibleRootModel
import R5AdmissibleDomain
import R5AdmissibleModelSentence

/-! 用实际普通森林和命名程序拼接。模型端只剩指定内部程序的线性和无降列。 -/
set_option autoImplicit false
namespace R5AdmissibleRoot
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open R5AdmissibleDomain R5AdmissibleModel

/-- 为已有的命名头补入 D₁ 的层。这里对齐的是同一个环境 ω 和 L 的首不可数序数。 -/
theorem extend_layer {X : Type} [Nonempty X] {W : Relation X} (h : D₁ W) (A : DoubleHead W) :
    ∃ L : Layer W, L.toDoubleHead = A := by
  obtain ⟨M,w,ω₁,μ,c,n,q,k,l,s⟩ := h
  have eq := Schema.omega_unique M n A.H.least
  subst w
  letI : Nonempty (Obj W) := ⟨A.H.natural⟩
  obtain ⟨a,j,le⟩ := A.H.class_first q
  have u : a = A.a := by
    rcases A.H.class_kp.compare j.1 A.least.1 with m|m|m
    · exact (j.2.1 (A.least.2.2 _ m)).elim
    · exact m
    · exact (A.least.2.1 (j.2.2 _ m)).elim
  subst a
  let i : Obj W := ⟨μ,M.inL_ord l.ord⟩
  let b : Obj W := ⟨c,l.isL M⟩
  exact ⟨⟨A,ω₁,q,le,i,b,k,(A.H.class_level i b).mpr l,s⟩,rfl⟩

variable {c : Checker} (k : Implementation c)

/-- 针对同一份 k 的内部义务。量词在 L 的数和集合上，不用外部良基性替代。 -/
def Internal := ∀ {X : Type} [Nonempty X] {W : Relation X} (L : Layer W),
  L.ActualScene → ∀ r : Obj W, Reads k L.original r →
    Linear (inL W) L.H.natural r ∧ ¬∃ g, Fall (inL W) L.H.natural L.H.natural r g

theorem inner_of_D₁ {X : Type} [Nonempty X] {W : Relation X} (h : D₁ W)
    (A : DoubleHead W) (u : Internal k) : Inner k A := by
  obtain ⟨L,rfl⟩ := extend_layer h A
  obtain ⟨r,e⟩ := R5AdmissibleModel.graph L.original (indexOf k.index)
  exact ⟨r,e,u L L.actual_scene r e⟩

open R5AdmissibleModel.Syntax (D₁Named named_first named_models)

theorem proved (pr : Proofs c S) (u : Internal k) :
    Bare.proves D₁Named (declared k (pr.sound standard_valid)) := by
  have base : Schema.KNamed ⊆ D₁Named := fun _ h => .inr h
  apply proves k _ (fun _ h => named_first h) base
  exact model_ranks k base fun _ m A _ => inner_of_D₁ k (named_models.mp m).1 A u

/-- 外部构造本身只需要句法检验器的正确性，不依赖内部证明可靠性。 -/
theorem external (pr : Proofs c S) :
    ∃ P : OneY.PairPTO.Calibration.Presentation,
      OneY.PairPTO.Calibration.NoSearch P.index ∧ P.lt = earlier c ∧
      (Declared.ofFull P).otp = position (pr.sound standard_valid) [] + 1 ∧
      sizeS < (Declared.ofFull P).otp := by
  let s := pr.sound standard_valid
  exact ⟨H (canonical c) s,(canonical c).primitive,rfl,root_last _ _,
    size_strict pr low standard_valid _⟩

theorem theory_strict (pr : Proofs c S) (u : Internal k) : sizeS < Bare.pto D₁Named :=
  (size_strict pr low standard_valid k).trans_le (Bare.otp_le (proved k pr u))

/-- 只用一个命名程序，严格比较的两端均指向它。 -/
theorem chain (pr : Proofs c S) (u : Internal k) (p : PerSeed) :
    let s := pr.sound standard_valid
    B p.globalWO ≤ sizeS ∧ sizeS ≤ position s [] ∧
    position s [] < (declared k s).otp ∧ (declared k s).otp ≤ Bare.pto D₁Named ∧
    (declared k s).otp = position s [] + 1 ∧ Bare.proves D₁Named (declared k s) :=
  ⟨p.bound,size_root pr low standard_valid,root_strict k _,Bare.otp_le (proved k pr u),
    root_last k _,proved k pr u⟩

theorem ordinary_strict (pr : Proofs c S) (u : Internal k)
    (p : PerSeed) : B p.globalWO < Bare.pto D₁Named :=
  p.bound.trans_lt (theory_strict k pr u)

theorem upper {Δ : Set Formula} (pr : Proofs c S) (u : Internal k) (p : PerSeed)
    (pure : ∀ a ∈ Δ, a.firstOrder)
    (entails : ∀ {X : Type} [Nonempty X] (W : Relation X), Schema.Models W Δ → Schema.Models W D₁Named) :
    B p.globalWO < Bare.pto Δ :=
  (ordinary_strict k pr u p).trans_le (consequence (fun _ h => named_first h) pure entails)

end R5AdmissibleRoot
