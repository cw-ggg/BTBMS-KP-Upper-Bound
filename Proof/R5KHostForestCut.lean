import R5KHostAddressBarrier
import R5KWideTransferGame

/-! 截段再补齐的比较码须在任意 PA 解释中正确。位化步骤参照上游
OneYTruth.ACA.RawDescent.compare_code，模型转移沿用 R5KSeedSource.transfer。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace R5KHostForest
open OneY.PairPTO OneY.PairPTO.ACA Calibration Second Geo OmegaY.PTO Gap
open Thin Reduct GapStudy.Separation Ordinal R5KFullRoute R5KUniformSource
open Nat.Partrec (Code)
open scoped Classical

variable {T : Presentation} {N : Type} {W : ℕ → N → N → Prop}

def testBelow (c : Code) (a : ℕ) : Code := .comp c (.pair .left (.const a))

def domain (c : Code) (a : ℕ) := some (indexOf (testBelow c a))

theorem recognizes (c : Code) (a i : ℕ) :
    Descent.inside standard (domain c a) i ↔ standard (indexOf c) i a := by
  let R := RawModel.standardModel
  have k : R.run (.const a) (R.pair i i) a := by
    have e := R5KSeedSource.constant R a (R.pair i i)
    change R.run _ _ (Sentence.num Raw.standardModel a) at e
    rwa [Sentence.num_nat] at e
  exact (R.test _ _ _).trans ((R.comp_eval (R.pair_eval (R.left_eval i i) k)).trans
    (R.test _ _ _).symm)

abbrev pad (c : Code) (a : ℕ) (W : ℕ → N → N → Prop) :=
  Declared.padded W (domain c a) (indexOf c)

theorem compilePad {c : Code} (ns : NoSearch c) (a : ℕ) :
    ∃ b : Code, NoSearch b ∧ (∀ x y, b.eval (Nat.pair x y) =
      Part.some (if pad c a standard x y then 1 else 0)) ∧
      ∀ {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (_ : RawModel W),
        W (indexOf b) = pad c a W := by
  have check : NoSearch (testBelow c a) := ⟨ns,trivial,NoSearch.const a⟩
  have l := Raw.PR.id.left
  have r := Raw.PR.id.right
  have x := l.rel l check
  have y := r.rel r check
  obtain ⟨d,h,k⟩ := (x.neg.and (y.neg.and (l.rel r Raw.order_noSearch))).or
    (y.and (x.neg.or (l.rel r ns)))
  have ok {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop}
      (R : RawModel W) (i j : N) : R.run (Raw.bit d) (R.pair i j) R.one ↔ pad c a W i j := by
    simp only [R.bit_iff d h,k,R.left_pair,R.right_pair]
    rfl
  refine ⟨Raw.bit d,Raw.bit_noSearch h,?_,fun R => funext fun i => funext fun j =>
    propext ((R.test _ _ _).trans (ok R i j))⟩
  intro i j
  let R := RawModel.standardModel
  apply Part.eq_some_iff.mpr
  split
  · exact (ok R _ _).mpr (by assumption)
  exact (R.bit_output d h (R.pair i j)).resolve_right (mt (ok R i j).mp (by assumption))

theorem restricted [Nonempty N] {D : (N → Prop) → Prop} (m : ModelOf paBase W D)
    {r : ℕ} (d : Option ℕ)
    (l : IsStrictTotalOrder {x // Descent.inside W none x} (fun x y => W r x.val y.val))
    (v : Descent.OnDomain W D none r) :
    IsStrictTotalOrder N (Declared.padded W d r) ∧ Induct D (Declared.padded W d r) := by
  obtain ⟨_,o,_⟩ := m.pa
  refine ⟨Declared.linear o ?_,Declared.induction m ?_⟩
  · exact { irrefl := fun x => l.irrefl ⟨x.val,trivial⟩
            trans := fun x y z => l.trans ⟨x.val,trivial⟩ ⟨y.val,trivial⟩ ⟨z.val,trivial⟩
            trichotomous := fun x y e f => Subtype.ext (congrArg (fun a : {x // Descent.inside W none x} => a.val)
              (l.trichotomous ⟨x.val,trivial⟩ ⟨y.val,trivial⟩ e f)) }
  apply (Descent.restrict_iff m _ _).mp
  intro Y hY prog x
  exact v _ hY (fun i _ ih => prog i fun j l => ih j trivial l.2.2) x trivial

theorem transfer (p : provable (Declared.ofFull T)) (a : ℕ) (U : Presentation)
    (same : ∀ {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (_ : RawModel W),
        W (indexOf U.index) = pad T.index a W) : provable (Declared.ofFull U) := by
  unfold provable at p ⊢
  rw [Schema.same_wo,Bare.proof_iff (fun _ h => Schema.marked_first h)] at p ⊢
  intro V _ R hyp
  obtain ⟨M,_⟩ := (Bare.plus_models 1).mp (Schema.blocks hyp 0)
  let H := M.toHeadData
  obtain ⟨_,g⟩ := Bare.named H
  letI : Nonempty (Num R) := g.frame.sorts.num
  have m := Bare.Reglue.arithmetic H
  obtain ⟨l,i⟩ := (Bare.valid_wo H _).mp (p R hyp)
  obtain ⟨O,ord,z,s,pred,_⟩ := m.pa
  obtain ⟨_,hy⟩ := m.existsSet
  obtain ⟨o,zero,S,_⟩ := RawModel.of_raw O ord z s pred (m.ti_with hy)
  obtain ⟨lin,ind⟩ := restricted m (domain T.index a) l i
  change IsStrictTotalOrder _ (pad T.index a _) at lin
  change Induct _ (pad T.index a _) at ind
  rw [← same S] at lin ind
  apply (Bare.valid_wo H _).mpr
  exact ⟨{ irrefl := fun x => lin.irrefl x.val
           trans := fun x y z => lin.trans x.val y.val z.val
           trichotomous := fun x y u v => Subtype.ext (lin.trichotomous x.val y.val u v) },
    fun Y hY pr x _ => ind Y hY (fun j ih => pr j trivial fun k _ e => ih k e) x⟩

end R5KHostForest
