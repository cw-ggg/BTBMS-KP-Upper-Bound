import R5KZeroStrict
import KPLevels.OmegaK

/-! Discharge every standard arity by the existing KP phase recursion.
Only arithmetic truth is transported along the number equivalence.
Induction is pulled back separately via the placement's set rank. -/
set_option autoImplicit false
namespace R5KZero
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Second Raw Transfer
open OmegaY.PTO Gap Thin Reduct GapStudy.Separation
variable {N U : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}
  {V : ℕ → U → U → Prop} {P : N → Prop}

theorem slice_num (h : Transfer standard W P) (A : Raw W) (n : ℕ) :
    slice A (Sentence.num A n) = W (indexOf (Fair.Code.presentation n 0).index) := by
  let σ : ℕ → Symbol := fun i => if i = 0 then .param else if i = 1 then .fixed (runIndex (.const n))
    else if i = 2 then .both (indexOf whole.index) else .fixed (indexOf (Fair.Code.presentation n 0).index)
  let p := all' 0 (all' 1 (arr (.rel 0 0 0) (arr (.rel 1 0 0)
    (all' 0 (iff' (.rel 2 0 1) (.rel 3 0 1))))))
  have t (B : Type) (Y : ℕ → B → B → Prop) (R : Raw Y) (k : B) (Q : B → Prop) (ρ : ℕ → B) :
      p.Real (interpret R k ∘ σ) Q ρ ↔ (k = Sentence.num R n →
        slice R k = Y (indexOf (Fair.Code.presentation n 0).index)) := by
    simp only [p,real_all,real_arr,real_iff,Fml.Real,Function.comp_apply,
      Function.update_self,Function.update_of_ne (show (0 : ℕ) ≠ 1 by decide),
      Function.update_of_ne (show (1 : ℕ) ≠ 0 by decide)]
    change (∀ x y, k = x → Y (runIndex (.const n)) x x → ∀ z, slice R k z y ↔
      Y (indexOf (Fair.Code.presentation n 0).index) z y) ↔ _
    rw [Sentence.graph_const R n]
    exact ⟨fun f e => funext fun z => funext fun y => propext (f k y rfl e.symm z),
      fun f x y e v z => by rw [f (e.trans v.symm)]⟩
  apply (t _ _ A (Sentence.num A n) P (fun _ => Sentence.num A n)).mp _ rfl
  apply parameters h A σ p (by simp [p,all',arr,iff',Fml.Pure])
  intro k ρ
  apply (t _ _ _ _ _ _).mpr
  intro e
  rw [e,Sentence.num_nat,std_slice,standard_order]
  rfl

theorem pure_iso (e : N ≃ U) (agree : ∀ i x y, V i (e x) (e y) ↔ W i x y)
    (f : Fml) (ρ : ℕ → N) : f.Real V (fun _ => False) (e ∘ ρ) ↔
      f.Real W (fun _ => False) ρ := by
  induction f generalizing ρ with
  | eq => exact e.injective.eq_iff
  | rel => exact agree _ _ _
  | pred => rfl
  | neg _ ih => exact not_congr (ih _)
  | and _ _ ih jh => exact and_congr (ih _) (jh _)
  | ex _ _ ih =>
    rw [Fml.Real,Fml.Real,← e.exists_congr_right]
    exact exists_congr fun _ => by rw [← Function.comp_update];exact ih _

theorem copy_truth (e : N ≃ U) (agree : ∀ i x y, V i (e x) (e y) ↔ W i x y)
    (h : ModelOf numberTruth W D) {E : (U → Prop) → Prop} (g : ModelOf paBase V E) :
    ModelOf numberTruth V E := by
  refine ⟨g.existsSet,?_⟩
  intro p t
  cases t with
  | induction => exact g.base _ .induction
  | comp a b => exact g.base _ (.comp a b)
  | number b =>
    intro ρ η _
    apply (p.forget_real b.1 V E (fun _ => False) ρ η).mpr
    have u := (pure_iso e agree p.forget (e.symm ∘ ρ)).mpr
      ((h.transfer (fun _ => False)).truth _ (p.pure b.1) b.2 _)
    simpa only [← Function.comp_assoc,Equiv.self_comp_symm,Function.id_comp] using u

open Thin.HeadClock HeadClock.NameEval GapStudy.Phases

theorem lifted {k : ℕ} (A : Thin.Model true (k+1) V)
    (p : RankTransfer.Placement A.toHeadData W D) (h : ModelOf numberTruth W D) :
    Induct D (W (indexOf (Fair.Code.presentation k 0).index)) := by
  letI : Nonempty U := ⟨A.omega⟩
  obtain ⟨B,g⟩ := Eliminate.expanded A
  letI : Nonempty (Num V) := g.frame.sorts.num
  have a : ModelOf paBase (Eliminate.relation A.toHeadData) (Reals V) := by
    rw [← Eliminate.tests_eq];exact g.frame.aca
  have m := copy_truth p.e p.agree h a
  have s : Valid (Eliminate.relation A.toHeadData) (Reals V) (Sentence.scheme k 0) := by
    rw [← Eliminate.tests_eq]
    exact Defined.proof_iff.mp (Original.scheme k 0) _ B g
  obtain ⟨S,ord,z,su,pred⟩ := (Sentence.raw_of_truth m).raw
  let R := S
  have single := single_of_scheme R k m.existsSet s
  have ti := slice_induction m R _ single
  rw [slice_num (m.transfer (fun _ => False))] at ti
  have all (Y : ℕ → N → N → Prop) (i : ℕ) : Declared.padded Y none i = Y i :=
    funext fun _ => funext fun _ => propext (Declared.within trivial trivial)
  rw [← all W]
  apply p.lift
  rw [show Declared.padded (Eliminate.relation A.toHeadData) none
    (indexOf (Fair.Code.presentation k 0).index) = _ from
    funext fun _ => funext fun _ => propext (Declared.within trivial trivial)]
  exact Readback.minima a ti

theorem fixed [Nonempty U] (m : Schema.Models V Schema.Marked) (H : HeadData V)
    (r : ModelOf numberTruth (Eliminate.relation H) (Reals V))
    (R : Raw (Eliminate.relation H)) (n : ℕ) :
    Induct (Reals V) (slice R (Sentence.num R n)) := by
  rw [slice_num (r.transfer (fun _ => False))]
  obtain ⟨M,_⟩ := Schema.marked_models.mp m
  obtain ⟨G,_⟩ := (Bare.plus_models 1).mp (Schema.blocks m 0)
  have o : H.omega = G.omega := (G.nameOmega _).mp ((H.nameOmega _).mpr rfl)
  have e : Eliminate.relation H = Eliminate.relation G.toHeadData := by
    have t : NatPlus.wObj H = NatPlus.wObj G.toHeadData := Subtype.ext o
    unfold Eliminate.relation
    rw [t]
    rfl
  rw [e] at r ⊢
  letI := GapStudy.Joint.Old.numbers G.toHeadData
  let B : OldDef.Base := ⟨_,V,G.toHeadData⟩
  obtain ⟨_,_,T,⟨P⟩⟩ := Schedule.promotes (n+1) B G.vl G.ac G.hc G.no (placement _)
    (solve M B.H (n+1) (Schedule.process (n+1) B)
      (OldDef.Hist.Elementary.step (Schedule.elementary (n+1)) B))
  exact lifted T P r

/-- Only nonstandard arities still need a one-band table. -/
def Nonstandard : Prop := ∀ {U : Type} [Nonempty U] {V : ℕ → U → U → Prop},
  Schema.Models V Schema.Marked → ∀ H : HeadData V,
    ModelOf numberTruth (Eliminate.relation H) (Reals V) →
      ∀ (R : Raw (Eliminate.relation H)) k, (∀ n, k ≠ Sentence.num R n) →
        Single (Eliminate.relation H) (Reals V) k

theorem arithmetic_of_nonstandard (f : Nonstandard) : Arithmetic whole := by
  intro U _ V m H r
  obtain ⟨_,g⟩ := Bare.named H
  letI : Nonempty (Num V) := g.frame.sorts.num
  apply sum_of_slices r
  intro R k
  by_cases e : ∃ n, k = Sentence.num R n
  · obtain ⟨n,rfl⟩ := e
    exact fixed m H r R n
  exact slice_induction r R k (f m H r R k (fun n l => e ⟨n,l⟩))

theorem strict_nonstandard (f : Nonstandard) : omegaType < Bare.pto Schema.KNamed := by
  obtain ⟨T,_,p,l⟩ := guarded primitive (arithmetic_of_nonstandard f)
  rw [exact_type] at l
  exact l.trans_le ((Declared.full_le T).trans (Bare.otp_le p))

#print axioms fixed
#print axioms arithmetic_of_nonstandard
#print axioms strict_nonstandard
end R5KZero
