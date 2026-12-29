import R5KUniformSourceMachine

/-! 直接审查入口。所有结论均针对既有的原程序、语法标签、声明域和原 WO 公式。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace R5KUniformReview
open Nat.Partrec (Code)
open OneY.PairPTO OneY.PairPTO.ACA Second Calibration OmegaY.PTO.Gap Thin
open GapStudy.Separation R5KFullRoute Ordinal R5KUniformSource
open R5KUniformSource.Syntax (lastWO)
open R5KUniformSource.Derivation (accepts accepts_iff original)
open R5KSeedSource (tag lex)

/-- 此处没有呈示、停机、无搜索或良序前提。限定的是末句的形状。 -/
theorem raw_exact (c : Code) : (∃ n, accepts n (lastWO c)) ↔
    Derives (Readback.thin ∅) Schema.KNamed (lastWO c) := by
  rw [accepts_iff]
  have fp : (lastWO c).firstOrder := Eliminate.first (Reduct.tr_pure _)
  constructor
  · intro d
    apply Second.complete
    intro U _ V D ne _ hyp
    exact (Defined.pure_valid ne fp).mpr (rawBack d (W:=V) fun _ e =>
      (Defined.pure_valid ne (Schema.named_first e)).mp (hyp _ e))
  intro d
  apply Second.complete
  intro U _ V D ne _ hyp
  have m : Schema.Models V R5KOmegaOneRule.named := fun _ e =>
    (Defined.pure_valid ne (R5KOmegaOneRule.named_first e)).mp (hyp _ e)
  exact (Defined.pure_valid ne fp).mpr
    (Second.sound d (fun _ e => (Set.notMem_empty _ e).elim) (R5KOmegaOneRule.forget m))

/-- 输入可含搜索。标签检查的是替换后的程序和相应的位化索引。 -/
theorem decode (n : ℕ) (c b : Code) :
    test (tag (Nat.pair n (indexOf c)) b) ↔
    b = Raw.bit (RawSyntax.plain c) ∧ accepts n (lastWO (RawSyntax.plain c)) := by
  simp [test,R5KSeedSource.tag,originalCode,ticket,input,indexOf]

/-- 实际可接入的每个无搜索全域呈示，原 WO 可证恰好给出完整一块。 -/
theorem actual (T : Presentation) (k : NoSearch T.index) :
    provable (Declared.ofFull T) ↔ ∃ n, ∀ i, inside host (Nat.pair (stamp n T.index) i) := by
  unfold provable
  rw [← original]
  have e (n i : ℕ) : inside host (Nat.pair (stamp n T.index) i) ↔
      accepts n (lastWO T.index) := by
    rw [link.agree]; simp only [Live,key,Nat.unpair_pair,stamp_test n _ k]
  exact exists_congr fun n => ⟨fun h i => (e n i).mpr h,fun h => (e n 0).mp (h 0)⟩

/-- 所有小于 κ 的序数之上，都有源程序和实际入域的整块。 -/
theorem cofinal (α : Ordinal.{0}) (l : α < κ) :
    ∃ T : Presentation, NoSearch T.index ∧ provable (Declared.ofFull T) ∧ α < T.otp ∧
      ∃ n, ∀ i, inside host (Nat.pair (stamp n T.index) i) := by
  obtain ⟨Q,p,rfl⟩ := R5KFairOrdinary.source_iff.mpr l
  obtain ⟨T,k,d,h⟩ := R5KClosure.witness Q p.1
  exact ⟨T,k,d,(epsilonAbove_lt _).trans h,(actual T k).mp d⟩

/-- 可接受的大块由独立于统一宿主的既有定理给出。 -/
theorem inhabited : ∃ T : Presentation, NoSearch T.index ∧
    provable (Declared.ofFull T) ∧ OmegaY.PTO.omegaType < T.otp ∧
    ∃ n, ∀ i, inside host (Nat.pair (stamp n T.index) i) := by
  obtain ⟨T,k,p,h⟩ := R5KStrictFinal.witness
  exact ⟨T,k,p,h,(actual T k).mp p⟩

/-- 宿主关系若直接读作全域关系，存在自环。 -/
theorem outside : ∃ i, ¬inside host i ∧ standard host.rel i i := by
  let a := tag 0 (.const 1)
  let i := Nat.pair a 0
  have v : standard lex i i := by
    apply (R5KSeedSource.lex_iff RawModel.standardModel i i).mpr
    refine .inr ((R5KSeedSource.edge RawModel.standardModel a a 0 0).mpr ⟨rfl,?_⟩)
    change 1 ∈ R5KSeedSource.machine.eval (Nat.pair a (Nat.pair 0 0))
    rw [R5KSeedSource.machine,R5KSeedSource.machine_exists.choose_spec]
    exact RawModel.standardModel.one_eval _
  exact ⟨i,fun h => host.wo.wf.irrefl.irrefl ⟨i,h⟩ v,v⟩

/-- 具体宿主的闭合结论，逐个初段给出同一关系号和原 WO 的推导。 -/
theorem closed : host.otp = Bare.pto Schema.KNamed ∧
    ¬Derives (Readback.thin ∅) Schema.KNamed (Original.wo host) ∧
    ∀ x : Row host, ∃ Q : Declared.Order, Q.rel = host.rel ∧
      Derives (Readback.thin ∅) Schema.KNamed (Original.wo Q) ∧
      Q.otp = @typein _ (Prior host) host.wo x ∧
      ∀ i, inside Q i ↔ inside host i ∧ standard host.rel i x.val := by
  refine ⟨height,(link.total valid covers).2.1,fun x => ?_⟩
  obtain ⟨Q,s,e,d⟩ := proper x
  exact ⟨Q,s.1,s.2.1.1,e,d⟩

/-- 给定声明序能否同构到某个真截段，只取决于其序型是否严格小于 κ。 -/
theorem spectrum (T : Declared.Order) :
    (∃ Z, Slice host Z ∧ Nonempty (Prior T ≃r Prior Z)) ↔ T.otp < κ := by
  letI := T.wo
  letI := host.wo
  constructor
  · rintro ⟨Z,s,e⟩
    letI := Z.wo
    have h : T.otp = Z.otp := type_eq.mpr e
    exact h.trans_lt ((slice_lt s).trans_eq height)
  intro l
  obtain ⟨x,e⟩ := typein_surj (Prior host) (l.trans_eq height.symm)
  obtain ⟨Z,s,t,_⟩ := proper x
  letI := Z.wo
  exact ⟨Z,s,type_eq.mp (t.trans e).symm⟩

/-- 原行不可拼合可以与逐个同构到同一宿主截段同时成立。 -/
theorem copies : ∃ P : ℕ → Declared.Order,
    (∀ n, SourceTree (P n) ∧ (P n).rel = lex ∧ (P n).otp = n ∧
      ∃ Z, Slice host Z ∧ Nonempty (Prior (P n) ≃r Prior Z)) ∧
    (∀ m n, m < n → Slice (P n) (P m)) ∧ ¬ ∃ Q, ∀ n, Slice Q (P n) := by
  obtain ⟨P,p,h,_,d⟩ := R5KSeedSource.finite_example
  exact ⟨P,fun n => ⟨(p n).1,(p n).2.1,(p n).2.2,
    (link.total valid covers).2.2 _ (p n).1⟩,h,d⟩

#print axioms raw_exact
#print axioms decode
#print axioms actual
#print axioms cofinal
#print axioms inhabited
#print axioms outside
#print axioms closed
#print axioms spectrum
#print axioms copies
open OmegaY.PTO.Gap.Reduct R5KUniformSource.Model in
/-- 每个外部的 ω₁ 子集都可单独编码，模型整体不受单个成员集的基数上界约束。 -/
theorem many : Nonempty (Set Ω.ToType ↪ U) := by
  let f : Ω.ToType → U := fun i => ord (typein_lt_self i).le
  have injf : Function.Injective f := by
    intro i j e
    have h := congrArg el e
    simp only [f,el_ord] at h
    exact typein_injective (· < ·) (toZFSet_injective h)
  have mem (i) : Mem V (f i) R5KUniformSource.Model.top := by
    change el (f i) ∈ el R5KUniformSource.Model.top
    simp only [f,R5KUniformSource.Model.top,el_ord]
    exact toZFSet_mem_toZFSet_iff.mpr (typein_lt_self i)
  choose g hg using fun s : Set Ω.ToType => separate R5KUniformSource.Model.top (fun x => ∃ i ∈ s, f i = x)
  have e (s : Set Ω.ToType) (i) : Mem V (f i) (g s) ↔ i ∈ s := by
    rw [hg]
    exact ⟨fun ⟨_,j,m,a⟩ => injf a ▸ m,fun h => ⟨mem i,i,h,rfl⟩⟩
  refine ⟨⟨g,fun s t h => ?_⟩⟩
  ext i
  rw [← e,← e t,h]

#print axioms many
end R5KUniformReview
