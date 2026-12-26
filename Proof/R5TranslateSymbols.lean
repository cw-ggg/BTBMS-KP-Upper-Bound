import R5TranslateSymbolsRule

/-! 任一实际通过头。原子规则、末句的特定副本、通用图和实际读值共用同一套数据。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5TranslateSymbols
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateEnd R5TranslateImp R5TranslatePool
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse
open R5AdmissibleModel R5AdmissibleSemantics
open R5TranslateRows (Shifts Expand Axioms cap width ValidAt)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
    {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
    (h : N L) (A : AtomRule (inL V))

structure Result (b : Bool) (d : N L) (Q : Diagram R (ruleFor J R A d (R.right (R.right h))))
    (T q f : Obj V) : Prop where
  edges : Edges P h G
  agreed : Compatible R J d (R.right (R.right h))
  graphs : Graphs J (tests fuel d (R.right (R.right h)))
  one : Single (ruleFor J R A d (R.right (R.right h)))
  all : Supplies (ruleFor J R A d (R.right (R.right h))) J.n L
  reads : Q.Reads T
  decoder : R5TranslateRows.Decoder R Q.d T Q.I
  general : ∀ {p x n a c σ}, Sub (inL V) J.n n → Maps L n a c σ → Syntax R x p →
    ∃! g, Q.I p n σ g
  last : Copy R J h Q.d T Q.I (R5TranslateImp.Atom J) b d q
  final : J.End f
  wf : Well (inL V) f J.n
  eval : Witness J q f
  localTruth : R5TranslateRows.Local J (size R J).val q f
  use : Shifts R h Q.I → Expand R h (cap R h (width J R)) Q.I →
    ∀ extra, Axioms R h (cap R h (width J R)) Q.I (fun n p => J.Leaf n p ∨ extra n p) →
    ValidAt J extra → ¬∃ X, Mem (inL V) X F.B.D.val ∧ J.Describes X

variable {h}

theorem result (ok : Strict R h) (edges : Edges P h G) {b : Bool} {d : N L}
    (m : R.left (R.right h) = Tag R b d)
    (code : lastProg.val R (R.right h) = source R b d (R.right (R.right h)))
    (g : Graphs J (tests fuel d (R.right (R.right h))))
    (s : Shared J (tests fuel d (R.right (R.right h))))
    (a : Single A) (v : Supplies A J.n L) :
    ∃ Q : Diagram R (ruleFor J R A d (R.right (R.right h))), ∃ T q f, Result R J h A b d Q T q f := by
  have k := compatible R J (faithful R) s
  have one := oneFor J R A a k
  have all := totalFor J R A v d (R.right (R.right h))
  obtain ⟨Q⟩ := R5TranslatePool.graph R (ruleFor J R A d (R.right (R.right h)))
  obtain ⟨T,r⟩ := Q.project
  obtain ⟨q,cp⟩ := copy_of_code Q J ok r m code (supplyFor J R A _ _)
  obtain ⟨f,t,wf⟩ := J.has_end
  have dec := decodeFor J R A a k Q r
  exact ⟨Q,T,q,f,edges,k,g,one,all,r,dec,fun l z w => Q.fixed all one l z w,cp,t,wf,
    (witness_for R J P edges g m cp.tree t).2,bridge J R P edges g cp t,
    fun y z _ ax val => R5TranslateImp.reject J R P ok.1 edges g cp
      ⟨dec,y,z,ax,cp.ordinary⟩ val t wf⟩

theorem strict (ok : Accepted L P h) : Strict R h := (R5TranslateEnd.accepted R).mp ok

theorem same_head : Accepted L P h ↔ Accepted L D h ∧ Matches R (R.right h) :=
  R5TranslateEnd.refines R

theorem cert_iff (x y t : N L) : Machine.Cert R P h x y t ↔ Record L P h x y t := by
  refine ⟨record L P R,?_⟩
  have z : R.zero = (K L).zero :=
    (R5TruthArithmetic.zero_real R.zero R.zero).mp ((R.zero_graph _ _).mpr rfl)
  have s : R.S = (K L).S := funext fun i => (next L _ _).mp ((R.succ_graph i _).mpr rfl)
  have b (i : N L) : i < (K L).S i := by rw [← s,R.s]; exact R.M.lt_next _
  have grow {a : N L} {p : N L → Prop} (m : ∃i, a=(K L).S i ∧ p i) :
      ∃i, i<a ∧ a=(K L).S i ∧ p i := by
    obtain ⟨i,rfl,u⟩ := m
    exact ⟨i,b i,rfl,u⟩
  simp only [Machine.Cert,Machine.Dom,Machine.Yes,(proj L R).1,(proj L R).2,pair_eq L R,z,s]
  exact fun v => ⟨v.1.imp_right grow,v.2.1.imp_right grow,v.2.2⟩

theorem prepareFor (ok : Accepted L P h) (edges : Edges P h G) :
    ∃ K : F.Context G, Sub (inL V) J.v K.v ∧ (∀ i, i<8 → K.σ i=J.σ i) ∧
      ∃ b d, ∀ B' : AtomRule (inL V), Single B' → Supplies B' K.n L →
      ∃ Q : Diagram R (ruleFor K R B' d (R.right (R.right h))), ∃ T q f, Result R K h B' b d Q T q f := by
  have o := strict R ok
  obtain ⟨b,d,m,code⟩ := split_head R o
  obtain ⟨K,sub,_,_,_,p,g,s⟩ := prepare fuel d (R.right (R.right h)) J
  exact ⟨K,sub,p,b,d,fun B' => result R K B' o edges m code g s⟩

/-- 只要求一个实际通过头。等式填充只用于目录外的语法全定义性。 -/
theorem actual (F : R5UpperTruth.Frame L) (ok : Accepted L P h) :
    ∃ G : L.M, (∀ x y : N L, Graph.Entry (inL V) G.val x.val y.val ↔
      ∃ t, Machine.Cert R P h x y t) ∧
    ∃ J : F.Context G, ∃ b d,
      ∃ Q : Diagram R (ruleFor J R (equality L) d (R.right (R.right h))),
      ∃ T q f, Result R J h (equality L) b d Q T q f := by
  obtain ⟨G,edges⟩ := graph_record P L F h
  obtain ⟨J⟩ := F.context G
  obtain ⟨K,_,_,b,d,u⟩ := prepareFor R J ok edges
  exact ⟨G,fun x y => (edges x y).trans (exists_congr (fun t => (cert_iff R x y t).symm)),
    K,b,d,u _ (eq_one L) (eq_total L _)⟩

end
end R5TranslateSymbols
