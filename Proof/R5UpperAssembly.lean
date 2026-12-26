import R5UpperAssemblyWO
import R5UpperChecker
import R5UpperKBTruth
import R5UpperEnumeration

/-! 检查器、命名程序和上端理论均固定。D 在进入任意层之前选定。 -/
set_option autoImplicit false
namespace R5UpperAssembly
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open R5AdmissibleDomain R5AdmissibleRoot R5UpperKB R5UpperKB.Machine
open R5UpperChecker (checker proofs)
open R5UpperEnumeration (UNamed)
open R5UpperSeeds (native perSeed)
noncomputable section

abbrev fixed : Parts checker := parts checker
abbrev order (D : Parts checker) := declared (implementation D) (proofs.sound standard_valid)

theorem address (D : Parts checker) :
    NoSearch (implementation D).index ∧ (order D).dom = none ∧
    (order D).rel = indexOf (implementation D).index ∧
    standard (order D).rel = R5AdmissibleRoot.earlier checker ∧
    (∀ {X : Type} [LinearOrder X] [Zero X] {P : ℕ → X → X → Prop} (R : RawModel P),
      P (order D).rel = Cmp R D) ∧
    (order D).otp = position (proofs.sound standard_valid) [] + 1 ∧
    sizeS < (order D).otp := by
  obtain ⟨d,r,t⟩ := named (implementation D) (proofs.sound standard_valid)
  exact ⟨(implementation D).primitive,d,r,t,fun R => same D R,root_last _ _,
    size_strict proofs low standard_valid _⟩

/-- 守卫域 d 和比较 rIndex 成对出现在同一检查器通过的头中。 -/
theorem seed_head {m : ℕ} (h : native.Stops m) (D : Parts checker) :
    ∃ d p, (∀ i, standard d i i ↔ domain m i) ∧
      Proves (some d) R5UpperKernel.rIndex ∧
      standard (indexOf D.head.code) p (Nat.pair (d+1) R5UpperKernel.rIndex) := by
  obtain ⟨q,⟨e,_⟩,pr⟩ := R5UpperSeeds.seedProof h
  have claim : Proves (some q.d) R5UpperKernel.rIndex := e ▸
    (show Proves (some q.d) q.r from pr)
  obtain ⟨p,a⟩ := proofs.covers low (q.declared pr) (q.derives_same pr)
  refine ⟨q.d,p,q.dom,claim,?_⟩
  rw [std_test,accepts,Nat.unpair_pair,←e]
  exact a

variable {D : Parts checker} {extra : Leaves}

/-- 只依赖这两个实际程序号。不能用标准外延一致代替索引相同。 -/
theorem translate_iff {E : Parts checker}
    (head : indexOf D.head.code = indexOf E.head.code)
    (fuel : indexOf D.fuel.code = indexOf E.fuel.code) :
    Translate D extra ↔ Translate E extra := by
  unfold Translate Accepted Record
  rw [head,fuel]

/-- 名称和程序索引在 D₁ 到枚举图理论的转移中完全保留。 -/
theorem named_proof (leaf : LeafSound extra) (tr : Translate D extra) :
    Bare.proves UNamed (order D) :=
  R5UpperEnumeration.transfer (proved (implementation D) proofs (internal_of_tapes D leaf tr))

/-- 展开上端的理论、演算和句法。域标记为 none，直接保留受检实现的比较号。 -/
theorem sentence (leaf : LeafSound extra) (tr : Translate D extra) :
    Derives (Readback.thin ∅) (insert R5UpperEnumeration.Sentence.existsGraph Schema.KNamed)
      (Eliminate.translate (Reduct.tr (Descent.declaredWO none
        (indexOf (implementation D).index)))) :=
  named_proof leaf tr

theorem chain (higher : ∀ m, 2 ≤ m → native.Stops m)
    (leaf : LeafSound extra) (tr : Translate D extra) :
    let rootRank := position (proofs.sound standard_valid) []
    B (wo higher) ≤ sizeS ∧ sizeS ≤ rootRank ∧ rootRank < (order D).otp ∧
    (order D).otp ≤ Bare.pto UNamed ∧ (order D).otp = rootRank + 1 :=
  ⟨(perSeed higher).bound,size_root proofs low standard_valid,root_strict _ _,
    Bare.otp_le (named_proof leaf tr),root_last _ _⟩

theorem upper (higher : ∀ m, 2 ≤ m → native.Stops m)
    (leaf : LeafSound extra) (tr : Translate D extra) :
    B (wo higher) < Bare.pto UNamed :=
  R5UpperEnumeration.upper (implementation D) proofs (internal_of_tapes D leaf tr) (perSeed higher)

theorem fixed_upper (higher : ∀ m, 2 ≤ m → native.Stops m)
    (leaf : LeafSound extra) (tr : Translate fixed extra) :
    @Ordinal.type BTBMS.Std BTBMS.Std.lt (wo higher) < Bare.pto UNamed :=
  upper higher leaf tr

end
end R5UpperAssembly
