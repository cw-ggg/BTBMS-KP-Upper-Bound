import R5KSeedSourceJoin

/-! 顺序相加的单块和合并后的 K 证明。 -/
set_option autoImplicit false
noncomputable section
namespace R5KSeedSource
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration Geo OmegaY.PTO Gap
open Second Thin Reduct GapStudy.Separation R5KFullRoute Ordinal
open scoped Classical
variable (T : Presentation) (t : ℕ)

theorem single {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop}
    (R : RawModel W) {x y : N} (h : Descent.inside W (dom T t) x)
    (k : Descent.inside W (dom T t) y) : W lex x y ↔ W relation x y := by
  have e (i : N) (v : Descent.inside W (dom T t) i) : R.left i = num R (tag t T.index) :=
    (congrArg R.left (row_eq T t R v)).symm.trans (R.left_pair _ _)
  rw [lex_iff R,e _ h,e _ k,lt_self_iff_false,false_or]

def sortedIso : (fun x y : Line T t => standard lex x.val y.val) ≃r T.lt :=
  ⟨(iso T t).toEquiv,fun {x y} => ((single T t RawModel.standardModel x.property y.property).trans
    (std_edge T t x.property y.property)).symm⟩

def sorted : Declared.Order := by
  letI := T.wo
  refine ⟨dom T t,lex,decidable_domain T t,(decidable_edge T t).of_eq ?_,
    (sortedIso T t).toRelEmbedding.isWellOrder⟩
  intro z
  exact ⟨fun ⟨a,b,h⟩ => ⟨a,b,(single T t RawModel.standardModel a b).mpr h⟩,
    fun ⟨a,b,h⟩ => ⟨a,b,(single T t RawModel.standardModel a b).mp h⟩⟩

theorem sorted_otp : (sorted T t).otp = T.otp := by
  letI := T.wo
  letI := (sorted T t).wo
  exact type_eq.mpr ⟨sortedIso T t⟩

theorem sorted_proof (pr : provable (Declared.ofFull T)) : provable (sorted T t) := by
  have pf := transfer T t pr
  unfold provable at pf ⊢
  rw [Schema.same_wo,Bare.proof_iff (fun _ h => Schema.marked_first h)] at pf ⊢
  intro U _ V hyp
  obtain ⟨M,_⟩ := (Bare.plus_models 1).mp (Schema.blocks hyp 0)
  let H := M.toHeadData
  obtain ⟨_,g⟩ := Bare.named H
  letI : Nonempty (Num V) := g.frame.sorts.num
  have m := Bare.Reglue.arithmetic H
  obtain ⟨l,i⟩ := (Bare.valid_wo H _).mp (pf V hyp)
  obtain ⟨O,ord,z,s,pred,_⟩ := m.pa
  obtain ⟨_,hy⟩ := m.existsSet
  obtain ⟨o,zero,R,_⟩ := RawModel.of_raw O ord z s pred (m.ti_with hy)
  apply (Bare.valid_wo H _).mpr
  constructor
  · change Linear (Eliminate.relation H) (dom T t)
    unfold Linear
    rw [show (fun x y : {x // Descent.inside (Eliminate.relation H) (dom T t) x} =>
      Eliminate.relation H lex x.val y.val) = (fun x y => Eliminate.relation H relation x.val y.val)
      from funext fun x => funext fun y => propext (single T t R x.property y.property)]
    exact l
  intro Y hY prog x hx
  exact i Y hY (fun j hj ih => prog j hj (fun k hk u => ih k hk ((single T t R hk hj).mp u))) x hx

theorem join_proof {P Q Z : Declared.Order} (p : provable P) (q : provable Q)
    (l : P.rel = lex) (r : Q.rel = lex) (a : ℕ)
    (u : Z.dom = either a P.dom Q.dom) (v : Z.rel = lex) : provable Z := by
  unfold provable at p q ⊢
  rw [Schema.same_wo,Bare.proof_iff (fun _ h => Schema.marked_first h)] at p q ⊢
  intro U _ V hyp
  obtain ⟨M,_⟩ := (Bare.plus_models 1).mp (Schema.blocks hyp 0)
  let H := M.toHeadData
  obtain ⟨_,g⟩ := Bare.named H
  letI : Nonempty (Num V) := g.frame.sorts.num
  have m := Bare.Reglue.arithmetic H
  have hp := (Bare.valid_wo H _).mp (p V hyp)
  have hq := (Bare.valid_wo H _).mp (q V hyp)
  obtain ⟨O,ord,z,s,pred,_⟩ := m.pa
  obtain ⟨_,hy⟩ := m.existsSet
  obtain ⟨o,zero,R,_⟩ := RawModel.of_raw O ord z s pred (m.ti_with hy)
  apply (Bare.valid_wo H _).mpr
  unfold Bare.Holds at hp hq ⊢
  rw [l] at hp
  rw [r] at hq
  rw [u,v]
  exact ⟨linear_join R a hp.1 hq.1,induct_join m a hp.2 hq.2⟩
end R5KSeedSource
