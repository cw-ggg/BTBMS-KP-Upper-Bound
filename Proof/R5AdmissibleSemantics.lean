import R5AdmissibleSemanticsBound
import R5AdmissibleSemanticsProof
import R5AdmissibleSemanticsWindow

/-! 数值原子的集合图与内部公式的数归纳。 -/
namespace R5AdmissibleSemantics
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth
variable {U : Type} {V : Relation U} [Nonempty U]

/-- 固定算术测试符号可由一个集合图解释，输入允许模型的非标准数。 -/
theorem program_graph (B : Scene V) (k : ℕ) : ∃r,
    (∀x y, Graph.Entry V r x y → Mem V x B.H.omega ∧ Mem V y B.H.omega) ∧
    ∀i j : B.model.N, Graph.Entry V r i.val j.val ↔ B.model.pred k i j := by
  obtain ⟨r,h⟩ := B.kp.relation B.H.omega B.H.omega (R:=B.program k)
    (D1.bounded (B.test_program k (ident.fst id) (.snd _ _)))
  refine ⟨r,fun x y e => ⟨((h x y).mp e).1,((h x y).mp e).2.1⟩,fun i j => ?_⟩
  exact (h _ _).trans ((and_iff_right ((B.H.numbers _).mp i.property)).trans
    ((and_iff_right ((B.H.numbers _).mp j.property)).trans (B.program_iff k i j)))

/-- 在外层对固定真值表的任意内部码作数归纳。 -/
theorem numeric_induction (H : Core V) (a d t f p G i : U)
    (base : ∀x, Zero V x → Query V (Val.Append V) f p a d t G i x)
    (step : ∀x, Mem V x H.omega → Query V (Val.Append V) f p a d t G i x →
      ∀y, Check.Succ V x y → Query V (Val.Append V) f p a d t G i y) :
    ∀x, Mem V x H.omega → Query V (Val.Append V) f p a d t G i x := by
  obtain ⟨c,s,w,ha,hd,_⟩ := H.ready a d t
  have h : Def V {id} (fun x => Query V (TestAppend V c) f p a d t G i x) :=
    check_Query f p (.const _) (.const _) (.const _) (.const _) (.const _) (.const _) ident
  exact H.kp.nat_induct H.least (.small (h.congr fun _ => query_here H s w ha hd)) base step

end R5AdmissibleSemantics
