import R5KStrictFinal

/-! 用生成域、显式的 K 模型及原程序重述两个闭结论。 -/
set_option autoImplicit false
namespace R5KStrictAudit
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Second
open OmegaY.PTO Gap Thin Reduct GapStudy.Separation
open OmegaY.Expansion Dynamics

/-- 展开两个端点及良序可证性的定义，检查同名常量与隐参数。 -/
theorem endpoints :
    @Ordinal.type GeneratedExpr (fun s t => List.Lex (· < ·) s.val.val t.val.val)
      omegaY_generated_isWellOrder <
    sSup {o : Ordinal.{0} | ∃ Q : Declared.Order,
      Derives (Readback.thin ∅) (insert Schema.lMarker Schema.K) (Original.wo Q) ∧ Q.otp = o} :=
  R5KStrictFinal.strict

theorem executable (s t : GeneratedExpr) :
    (∃ n, (seed n).val = [1,n+2] ∧ Dynamics.Path (seed n) s.val) ∧
    (Before s t ↔ Relation.TransGen (fun a b : Expr => b.val ≠ [] ∧
      ∃ k, OmegaY.Expansion.expand b.val k = .ok a.val) s.val t.val) := by
  obtain ⟨n,p⟩ := s.property
  refine ⟨⟨n,rfl,p⟩,?_⟩
  have h : Step = (fun a b : Expr => b.val ≠ [] ∧
      ∃ k, OmegaY.Expansion.expand b.val k = .ok a.val) :=
    funext fun a => funext fun b => propext (step_iff_run a b)
  rw [← h]
  exact before_iff s t

theorem sum_iso : Nonempty (R5KZero.sum ≃r OmegaY.PTO.Before) :=
  Ordinal.type_eq.mp R5KZero.sum_exact

/-- K 的环境首不可数序数与用于解释 WO 的 L 首不可数序数分开量化。 -/
def KWO (Q : Declared.Order) : Prop := ∀ {U : Type} [Nonempty U] (V : Relation U),
  KP V → Schema.HasOmegaOne V → ∀ w a z, Head.Omega V w → FirstL V a w → RealLevel V a z →
    Valid (nameHead V w a z) (fun _ => True) (Original.wo Q)

theorem names_exist {U : Type} [Nonempty U] {V : Relation U}
    (M : KP V) (o : Schema.HasOmegaOne V) :
    ∃ w a z, Head.Omega V w ∧ FirstL V a w ∧ RealLevel V a z := by
  obtain ⟨w,b,n,q⟩ := o
  let H : Core V := ⟨M,w,n⟩
  obtain ⟨a,e,_⟩ := H.class_first q
  have k := (H.first_abs a).mp e
  obtain ⟨z,v,_⟩ := M.layers k.1
  exact ⟨w,a.val,z,n,k,v⟩

theorem kwo_iff (Q : Declared.Order) : KWO Q ↔ Bare.proves Schema.KNamed Q := by
  rw [Bare.proof_iff (fun _ e => Schema.named_first e)]
  constructor
  · intro h U _ V m
    obtain ⟨g,w,a,z,n,q,r,t⟩ := Schema.named_models.mp m
    obtain ⟨M,o⟩ := Schema.k_models.mp g
    exact t.reduces.symm ▸ h V M o w a z n q r
  intro h U _ V M o w a z n q r
  exact h _ (Schema.named_models.mpr ⟨Schema.k_models.mpr ⟨M.retag w a z,o⟩,
    w,a,z,n,q,r,Schema.Tagged.self _ _ _ _⟩)

theorem kwo_spectrum : sSup {o : Ordinal.{0} | ∃ Q, KWO Q ∧ Q.otp = o} =
    Bare.pto Schema.KNamed := by
  exact congrArg sSup (Set.ext fun _ => exists_congr fun Q => and_congr (kwo_iff Q) Iff.rfl)

/-- 从任一 K 模型取得 Marked 模型，数域间保留逐点双射。 -/
theorem marked_of_k {U : Type} [Nonempty U] {V : Relation U} (m : Schema.Models V Schema.K) :
    ∃ (T : Relation U) (B : DoubleHead T), Mem V = Mem T ∧ Schema.Models T Schema.KNamed ∧
      Schema.Models B.source Schema.Marked ∧ Nonempty (Num B.source ≃ Num T) := by
  obtain ⟨T,e,g⟩ := Schema.name_K m
  obtain ⟨B,t⟩ := Schema.head_of_named g
  exact ⟨T,B,e,g,B.marked,⟨B.numbers.trans (Equiv.cast (congrArg Num t.symm))⟩⟩

/-- 全数域的声明良序和原程序逐点同构。 -/
def fullIso (A : Presentation) : A.lt ≃r
    (fun x y : {i // Descent.inside standard (Declared.ofFull A).dom i} =>
      standard (Declared.ofFull A).rel x.val y.val) where
  toFun x := ⟨x,trivial⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    change standard (indexOf A.index) x y ↔ A.lt x y
    rw [standard_order]

theorem full_eq (A : Presentation) : (Declared.ofFull A).otp = A.otp := by
  letI := A.wo
  letI := (Declared.ofFull A).wo
  exact (Ordinal.type_eq.mpr ⟨fullIso A⟩).symm

/-- 排除全域无搜索可证呈示已达到 K 范数的可能。 -/
theorem extend {A : Presentation} (ns : NoSearch A.index)
    (p : Bare.proves Schema.KNamed (Declared.ofFull A)) :
    ∃ B : Presentation, NoSearch B.index ∧ Bare.proves Schema.KNamed (Declared.ofFull B) ∧
      A.otp < B.otp := by
  apply R5KZero.guarded ns
  intro U _ V m H _ Y hy prog x
  have pr := (Schema.same_wo _).mp p
  have v := (Bare.proof_iff (fun _ e => Schema.marked_first e) _).mp pr V m
  have ti := ((Bare.valid_wo H _).mp v).2
  exact ti Y hy (fun i _ ih => prog i fun j h => ih j trivial h) x trivial

theorem below_norm {A : Presentation} (ns : NoSearch A.index)
    (p : Bare.proves Schema.KNamed (Declared.ofFull A)) : A.otp < Bare.pto Schema.KNamed := by
  obtain ⟨B,_,q,l⟩ := extend ns p
  exact l.trans_le ((full_eq B).ge.trans (Bare.otp_le q))

theorem intermediate : ∃ A : Presentation, NoSearch A.index ∧
    (Declared.ofFull A).dom = none ∧ (Declared.ofFull A).rel = indexOf A.index ∧
    KWO (Declared.ofFull A) ∧ Bare.proves Schema.KNamed (Declared.ofFull A) ∧
    (Declared.ofFull A).otp = A.otp ∧ Nonempty (PrincipalSeg OmegaY.PTO.Before A.lt) ∧
    omegaType < A.otp ∧ A.otp < Bare.pto Schema.KNamed := by
  obtain ⟨A,n,p,h⟩ := R5KStrictFinal.witness
  letI := A.wo
  exact ⟨A,n,rfl,rfl,(kwo_iff _).mpr p,p,full_eq A,Ordinal.type_lt_iff.mp h,h,below_norm n p⟩

#print axioms R5KStrictFinal.strict
#print axioms R5KStrictFinal.witness
#print axioms intermediate
end R5KStrictAudit
