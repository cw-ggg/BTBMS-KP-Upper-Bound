import R5KWideSeedStack

/-! 普通展开中的整条有序和，及声明域的真实地址。 -/
set_option autoImplicit false
noncomputable section
namespace R5KWideSeed
open BTBMS QB.History.Phys R5KLowerRestart Route R5KFullRoute Ordinal
open R5TRExtraComplete (globalWO)
open R5KLowerPrice.Bridge (ready emit start first_lower)
open R5KLowerGap (fourth)
open R5KFairOrdinary (ρ B o M)
open Frozen
open OmegaY.PTO.Gap
open OneY.PairPTO.KB

abbrev top : BTBMS.Std := ⟨ready,ready_std⟩

theorem top_lt : top.val < fourth.val :=
  R5KUpper.reach_lt (.seed 4) (by decide +kernel)
    ((show Reach (seed 4) _ from ⟨_,start⟩).then_pos first_lower)

abbrev rows := ((· < ·) : D → D → Prop)
abbrev order := Prod.Lex ((· < ·) : ℕ → ℕ → Prop) rows

def stack : order ↪r prior top := by
  letI := o
  letI := globalWO
  refine RelEmbedding.ofMonotone (fun a : ℕ × D => sector a.1 a.2) ?_
  intro a b h
  cases h with
  | left _ _ l => exact jump l _ _
  | right _ l => exact same _ l

theorem product : M * omega0 ≤ ρ top ∧ ρ top < ρ fourth ∧ ρ fourth < ρ extra ∧
    ρ extra < ρ fifth ∧ ρ fifth < B := by
  letI := o
  letI := globalWO
  refine ⟨?_,(typein_lt_typein _).mpr top_lt,(typein_lt_typein _).mpr fork.2,
    (typein_lt_typein _).mpr (strict_path fork.1 (by decide)),typein_lt_type _ _⟩
  have h := stack.ordinal_type_le.trans_eq (type_subrel BTBMS.Std.lt top)
  rw [type_prod_lex] at h
  exact (congrArg (M * ·) type_nat_lt.symm).trans_le h

theorem strip (a : ℕ × D) : ∃ s p, active (3*a.1) FairRun.route s a.2.val
    (stack a).val.val ∧ Path fifth.val (stack a).val.val (0::p) := by
  obtain ⟨s,h⟩ := (block (3*a.1) FairRun.route).seated a.2
  have l : (stack a).val.val < fourth.val := (high a.1 a.2).trans top_lt
  obtain ⟨p,k⟩ := locate fourth (stack a).val l.le
  exact ⟨s,p,h,left k⟩

theorem margin : ceiling o < M * omega0 := by
  have l : omega0 < M := by
    have p := R5KBandsAudit.large
    have u := (R5KFairOrdinary.addresses).1
    exact (p.trans_le (Ordinal.left_le_opow _ (omega0_pos.trans p))).trans u
  have pos := omega0_pos.trans l
  have step : M + omega0 < M * Order.succ 1 := by
    rw [Ordinal.mul_succ,mul_one]; exact add_lt_add_right l M
  have b : Order.succ (1 : Ordinal.{0}) < omega0 := isSuccLimit_omega0.succ_lt one_lt_omega0
  exact step.trans ((isNormal_mul_right pos).strictMono b)

theorem spectrum (l : M < κ) : M * omega0 < κ := by
  open OneY.PairPTO in
    have u := epsilonAbove_lt M
    have p := isPrincipal_add_omega0_opow (epsilonAbove M)
    rw [epsilonAbove_fixed] at p
    have v : 0 < M := by
      letI := o
      exact bot_le.trans_lt (typein_lt_type _ FairRun.graph.a)
    have k : M * omega0 ≤ epsilonAbove M := by
      apply le_of_not_gt
      intro g
      obtain ⟨b,t,h⟩ := ((isNormal_mul_right v).lt_iff_exists_lt isSuccLimit_omega0).mp g
      obtain ⟨n,rfl⟩ := lt_omega0.mp t
      suffices M * n < epsilonAbove M from this.asymm h
      clear h t
      induction n with
      | zero => rw [Nat.cast_zero,mul_zero]; exact v.trans u
      | succ n ih => rw [Nat.cast_succ,mul_add,mul_one]; exact p ih u
    exact k.trans_lt (R5KClosure.jump l)

/-- 新增区段上的真源可用原行读回区号和永久名字。 -/
theorem genuine (l : M < κ) :
    ∃ Q, SourceTree Q ∧ Q.otp = M * omega0 ∧ ¬Handles Q ∧ (∀ n, ¬Erase Q n) ∧
      (∃ h, StrictMono h ∧ Pass ready (Prior Q) (number Q) h) ∧
      ∃ e : Prior Q ≃r order,
        (∀ x, ∃ s, active (3*(e x).1) FairRun.route s (e x).2.val (stack (e x)).val.val) ∧
        (∀ x y, Prior Q y x → Can (stack (e x)).val.val (e y).1 (e y).2) ∧
        ∃ p : Row Q → List ℕ, (∀ x, Path fifth.val (stack (e x)).val.val (0::p x)) ∧
          ∀ x y, Before (p x) (p y) ↔ Prior Q x y := by
  letI := o
  letI := globalWO
  obtain ⟨Q,s,k⟩ := R5KFairOrdinary.source_iff.mpr (spectrum l)
  letI := Q.wo
  have large := margin.trans_eq k.symm
  have u : Q.otp = type order := by
    rw [type_prod_lex]
    exact k.trans (congrArg (M * ·) type_nat_lt.symm)
  obtain ⟨e⟩ := type_eq.mp u
  choose a p b v using fun x => strip (e x)
  have inj : Function.Injective (number Q) := fun x y t =>
    Subtype.ext (Prod.mk.inj (Prod.mk.inj (Encodable.encode_injective t)).2).2
  obtain ⟨h,m,w⟩ := uniform inj (fun x => Scan.mu (stack (e x)).val.val + 1)
  refine ⟨Q,s,k,fun t => (R5KFairOrdinary.mass_lt.trans large).not_ge ((R5KFullRoute.exact o).mp t),
    fun n t => large.not_ge ((finite_iff o s.1).mp ⟨n,t⟩).le,
    ⟨h,m,enough (fun x => stack (e x)) (fun _ _ g => stack.map_rel_iff.mpr
      (e.map_rel_iff.mpr g)) w⟩,e,fun x => ⟨a x,b x⟩,?_,p,v,?_⟩
  · intro x y t
    suffices ∀ i j : ℕ × D, order i j → Can (stack j).val.val i.1 i.2 from
      this _ _ (e.map_rel_iff.mpr t)
    intro i j c
    cases c with
    | left _ _ f => exact across f _ _
    | right _ f => exact within f _
  intro x y
  have r : Before (0::p x) (0::p y) ↔ Prior Q x y := ((v x).compare (v y)).trans
    (stack.map_rel_iff.trans e.map_rel_iff)
  simpa [Before] using r

#print axioms stack
#print axioms product
#print axioms genuine
end R5KWideSeed
