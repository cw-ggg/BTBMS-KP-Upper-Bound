import R5KUBOrdinary
import R5KForestUniformDiagonal

/-! 标准验票头只承诺禁止降列。允许任意域及部分比较程序。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace R5KTruthUpper
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO OneY.PairPTO.ACA Calibration Second Ordinal OmegaY.PTO.Gap
open R5AdmissibleDomain (S sizeS low standard_valid)
open R5AdmissibleRoot (accepts edge dom rel cert cert_iff)
open R5UpperChecker (checker proofs)
open R5KClosure (lab left_pr right_pr tree)
open scoped Classical Ordinal

abbrev ok := proofs.sound standard_valid
abbrev plus := S ∪ liftFormula '' numberTruth

def Supports (b : ℕ) := Derives (calculus base woAll) plus (liftFormula (inductionOn b))

theorem support_of {b : ℕ} {f : Formula} (d : Derives (calculus base woAll) S (liftFormula f))
    (u : ∀ (M : Model) (_ : Numeric M), ModelOf numberTruth M.pred (Reals M) →
      Valid M.pred (Reals M) f → Induct (Reals M) (M.pred b)) : Supports b := by
  apply OneY.PairPTO.ACA.Second.complete
  intro U _ W D ne v t
  obtain ⟨a,_⟩ := (Tagged.T_models (d:=0) ne).mp (fun _ l => t _ (.inl (low l)))
  have m := (base_iff a ne).mp v
  have k := History.truth_model m (fun p l => (lift_valid a ne p).mp (t _ (.inr ⟨p,l,rfl⟩)))
  exact (lift_valid a ne _).mpr (induction_valid (u _ m k ((lift_valid a ne f).mp
    (sound d v (fun _ l => t _ (.inl l))))))

theorem supported_full {Q : Declared.Order} (p : derives S Q) : Supports (indexOf Q.full.index) := by
  apply support_of (f:=Descent.declaredWO Q.dom Q.rel) p
  intro M m t d
  letI := M.num
  rw [Q.agreement (t.transfer (fun _ => False))]
  exact Declared.induction m ((min_iff m Q).mp ((WO_iff m Q).mp d).2)

theorem supported_head {h : ℕ} (a : accepts checker h) : ∃ b, standard b = edge h ∧ Supports b := by
  have re : REPred (fun z : ℕ × ℕ => edge h z.1 z.2) := by
    have v : PrimrecRel (fun (i t : ℕ) => cert h i.unpair.1 i.unpair.2 t) :=
      R5AdmissibleRoot.pr_cert (Primrec.const _) (left_pr Primrec.fst) (right_pr Primrec.fst) Primrec.snd
    have y : REPred (fun z : ℕ × ℕ => ∃ n, cert h (Nat.pair z.1 z.2).unpair.1 (Nat.pair z.1 z.2).unpair.2 n) :=
      (R5KForestUniform.search v).comp Primrec₂.natPair.to_comp
    apply y.of_eq
    intro z
    simp only [Nat.unpair_pair,cert_iff]
  obtain ⟨b,e⟩ := standard_names (edge h) re
  refine ⟨b,e,?_⟩
  have d := (proofs (dom h) (rel h)).mp ⟨h.unpair.1,by rw [R5AdmissibleRoot.recode_head]; exact a⟩
  apply support_of (f:=(Descent.descending (dom h) (rel h)).neg) d
  intro M m t v
  letI := M.num
  obtain ⟨P,y⟩ := m.existsSet
  let f := Thin.iffF (.rel b 0 1) (Descent.edge (dom h) (rel h) 0 1)
  have fo : f.firstOrder := by
    have w (i : ℕ) : (Descent.domain (dom h) i).firstOrder := by cases dom h <;> trivial
    simp [f,Thin.iffF,Descent.edge,Formula.imp,Formula.firstOrder,w]
  have q : numberTruth f := by
    refine ⟨fo,fun ρ => ?_⟩
    apply (Formula.forget_real _ fo standard (fun _ => True) (fun _ => False) ρ (fun _ _ => False)).mp
    unfold f
    rw [Thin.real_iffF,Formula.Real,Descent.edge_real,e]; rfl
  have eq : M.pred b = Descent.restrict M.pred (dom h) (rel h) := by
    funext x z
    have u := t.base _ (.number q) (Function.update (fun _ => x) 1 z) (fun _ => P) (fun _ => y)
    apply propext
    simpa only [f,Thin.real_iffF,Formula.Real,Descent.edge_real,Function.update_self,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)] using u
  rw [eq]
  exact (Descent.descent_iff m _ _).mp (v (fun _ => Classical.arbitrary _) (fun _ => P) (fun _ => y))

variable {E L : ACA.Rel}

theorem tree_order (w : WellFounded L) (r : ∀ x y, E x y → L (lab x) (lab y)) :
    IsWellOrder ℕ (tree E) := by
  let R := RawModel.standardModel
  have z : Geo.TI R.M L := fun _ _ f x => w.induction x f
  have u : Geo.TI R.M (tree E) := R5KClosure.kb_induction R (p:=R5KClosure.valid E) (L:=L)
    trivial (fun _ a i l => r _ _ (a i l)) z
  letI : IsStrictTotalOrder ℕ (tree E) := Geo.GuardKB.strict _ _ _
  exact {wf := ⟨u (Acc (tree E)) trivial Acc.intro⟩}

theorem short_tree {b : ℕ} (s : Supports b) (p : PrimrecRel E)
    (r : ∀ x y, E x y → standard b (lab x) (lab y)) (w : IsWellOrder ℕ (tree E)) :
    @type _ (tree E) w < sizeS := by
  obtain ⟨c,n,e⟩ := R5KUB.plain p
  obtain ⟨A,ns,eq,v⟩ := R5KUB.linearize n e w
  have d : Supports (indexOf A.index) := by
    apply OneY.PairPTO.ACA.Second.complete
    intro U _ W D ne g t
    obtain ⟨a,_⟩ := (Tagged.T_models (d:=0) ne).mp (fun _ l => t _ (.inl (low l)))
    let M := Tagged.model a
    letI := M.num
    have m : Numeric M := (base_iff a ne).mp g
    have k := History.truth_model m (fun p l => (lift_valid a ne p).mp (t _ (.inr ⟨p,l,rfl⟩)))
    apply (lift_valid a ne _).mpr
    apply induction_valid
    obtain ⟨P,h⟩ := m.existsSet
    have j := (real_inductionOn _ _ b).mp ((lift_valid a ne _).mp (sound s g t)
      (fun _ => Classical.arbitrary _) (fun _ => P) (fun _ => h))
    have z := R5KUB.pull (k:=indexOf c) k (left_pr Primrec.id)
      (fun x y l => r x y (e ▸ l)) j
    intro Y hy step
    obtain ⟨O,ord,o,su,pred,_⟩ := m.pa
    obtain ⟨lo,ze,R,sets⟩ := RawModel.of_raw O ord o su pred (m.ti_with hy)
    have y : Geo.Ad R.M Y := by rw [Geo.Ad,sets]; exact Definable.predicate _ _
    apply v R _ Y y step
    intro Z hz
    rw [Geo.Ad,sets] at hz
    exact z Z (m.closed hy hz)
  obtain ⟨T,t,l⟩ := Recode.from_induction low (A:=A) ns d
  have a : A.otp < sizeS := by
    rw [sizeS,← Recode.equivalent low]
    exact l.trans_le (Fragments.instance_le Primitive.reading (q:=T) t)
  letI := A.wo
  exact (show @type _ (tree E) w = A.otp from type_eq.mpr
    ⟨⟨Equiv.refl _,fun {x y} => by change A.lt x y ↔ tree E x y; rw [eq]⟩⟩).trans_lt a

end R5KTruthUpper
