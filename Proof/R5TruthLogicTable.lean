import R5UpperKBTruth

/-! 对任意内部公式池，命题联结词只约束同元数节点。其余子式可任取真值。 -/
set_option autoImplicit false
namespace R5TruthLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second BoundedDef Parse Truth R5AdmissibleSemantics
variable {U : Type} {V : Relation U} {a d t v n b f p q i j : U}

/-- 仅在所选池中核对否定和合取。相同子式码在整张表上只取一个布尔值。 -/
def Boolean (V : Relation U) (n b s : U) :=
  (∀ f, Mem V f b → ∀ p, Mem V p b → Node V f n 2 p → (Mem V f s ↔ ¬Mem V p s)) ∧
  (∀ f, Mem V f b → ∀ p, Mem V p b → ∀ q, Mem V q b →
    ∀ z, Node V f n 3 z → Graph.Pair V z p q → (Mem V f s ↔ Mem V p s ∧ Mem V q s))

def Taut (V : Relation U) (n f : U) :=
  ∃ b, Mem V f b ∧ (∀ p, Mem V p b → Well V p n) ∧
    ∀ s, Sub V s b → Boolean V n b s → Mem V f s

def EqAt (V : Relation U) (n f i j : U) := ∃ z, Node V f n 0 z ∧ Graph.Pair V z i j

def AndAt (V : Relation U) (n f p q : U) := ∃ z, Node V f n 3 z ∧ Graph.Pair V z p q

variable (H : Core V) (row : RowTest V a d t)
include H row

theorem and_iff (e : AndAt V n f p q) (wf : Well V f n) (mv : Mem V v d)
    (fv : R5AdmissibleSemantics.Fits V a v n) :
    Graph.Entry V t f v ↔ Graph.Entry V t p v ∧ Graph.Entry V t q v := by
  obtain ⟨_,h,k⟩ := e
  exact (node_iff H row h wf mv fv).trans (conj_iff k)

omit row in
theorem and_build (e : AndAt V n f p q) (wp : Well V p n) (wq : Well V q n) : Well V f n := by
  obtain ⟨_,h,k⟩ := e
  exact kp_well_and H wp.root.1 h k wp wq

theorem eq_iff {x y : U} (e : EqAt V n f i j) (mv : Mem V v d) (g : Graph.OnDomain V v n)
    (u : Graph.Entry V v i x) (l : Graph.Entry V v j y) :
    Well V f n ∧ (Graph.Entry V t f v ↔ x=y) := by
  obtain ⟨_,k,z⟩ := e
  obtain ⟨_,fin,len,_⟩ := (row.1.1 _).mp mv
  obtain rfl := H.same_length g len
  have wf := kp_well_atom H fin (.inl k) z (g.domain u) (g.domain l)
  exact ⟨wf,(node_iff H row k wf mv ((fits_iff row mv).mpr g)).trans (atom_iff false z g u l)⟩


theorem boolean_slice (pool : ∀ p, Mem V p b → Well V p n) (mv : Mem V v d)
    (fv : R5AdmissibleSemantics.Fits V a v n) :
    ∃ s, Sub V s b ∧ Boolean V n b s ∧ ∀ p, Mem V p b → (Mem V p s ↔ Graph.Entry V t p v) := by
  obtain ⟨s,h⟩ := H.kp.separate b (P:=fun p => Graph.Entry V t p v) (by kp_form)
  have read (p) (m : Mem V p b) : Mem V p s ↔ Graph.Entry V t p v :=
    (h _).trans (and_iff_right m)
  refine ⟨s,fun _ m => ((h _).mp m).1,⟨?_,?_⟩,read⟩
  · intro f mf p mp k
    rw [read _ mf,read _ mp]
    exact node_iff H row k (pool _ mf) mv fv
  intro f mf p mp q mq z k l
  rw [read _ mf,read _ mp,read _ mq]
  exact and_iff H row ⟨z,k,l⟩ (pool _ mf) mv fv

theorem taut_sound (h : Taut V n f) : TrueLine V a d t p n f := by
  obtain ⟨_,m,k,l⟩ := h
  intro v mv _ fv
  obtain ⟨s,u,e,r⟩ := boolean_slice H row k mv fv
  exact (r _ m).mp (l s u e)

end R5TruthLogic
