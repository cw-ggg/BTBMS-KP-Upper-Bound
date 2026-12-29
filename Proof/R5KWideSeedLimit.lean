import R5KWideSeedJoint

/-! 永久落点上的自适应应答可以接任意声明序，精确上限为 M·ω。 -/
set_option autoImplicit false
noncomputable section
namespace R5KWideSeed.Joint
open Ordinal BTBMS R5KFullRoute OmegaY.PTO.Gap Thin
open R5KLowerPrice.Bridge (ready)
open R5KFairOrdinary (o M)
open Frozen

variable {Q : Declared.Order}

def Plays (Q : Declared.Order) := ∃ R : Row Q → Cell → Prop,
    (∀ x L, ∃ i, ShowAll ready i L ∧ R x i) ∧
    ∀ x i, R x i → ∀ y, Prior Q y x → ∀ L, ∃ j, ShowAll (place i) j L ∧ R y j

theorem size : letI := o; type order = M * omega0 := by
  letI := o
  rw [type_prod_lex]
  exact congrArg (M * ·) type_nat_lt

theorem plays_iff : Plays Q ↔ Q.otp ≤ M * omega0 := by
  letI := o
  letI := Q.wo
  rw [← size]
  constructor
  · rintro ⟨R,b,c⟩
    have non (x : Row Q) : {i | R x i}.Nonempty := by
      obtain ⟨i,_,a⟩ := b x []
      exact ⟨i,a⟩
    have wf := (inferInstance : IsWellOrder _ order).wf
    choose f k least using fun x => wf.has_min _ (non x)
    have inc (x y) (h : Prior Q x y) : order (f x) (f y) := by
      obtain ⟨j,g,u⟩ := c y _ (k y) x h []
      exact (typein_lt_typein order).mp (((typein_le_typein order).mpr (least x j u)).trans_lt
        ((typein_lt_typein order).mpr ((joint_iff []).mp g)))
    exact (RelEmbedding.ofMonotone f inc).ordinal_type_le
  intro l
  obtain ⟨e⟩ := type_le_iff'.mp l
  refine ⟨fun x i => e x = i,fun x L => ⟨e x,showAll ready_std (start _) L,rfl⟩,?_⟩
  rintro x i rfl y g L
  exact ⟨_,(joint_iff L).mpr (e.map_rel_iff.mpr g),rfl⟩

theorem obstruction (l : M < κ) : ∃ Q, SourceTree Q ∧ Q.otp = Order.succ (M * omega0) ∧
    ¬Plays Q ∧ ∀ P, Slice Q P → Plays P := by
  have u := spectrum l
  have v := (Order.succ_le_iff.mpr (OneY.PairPTO.epsilonAbove_lt _)).trans_lt (R5KClosure.jump u)
  obtain ⟨Q,t,e⟩ := R5KFairOrdinary.source_iff.mpr v
  exact ⟨Q,t,e,fun g => (Order.lt_succ _).not_ge (e.ge.trans (plays_iff.mp g)),
    fun P h => plays_iff.mpr (Order.lt_succ_iff.mp ((slice_lt h).trans_eq e))⟩

theorem global_iff : (∀ Q, SourceTree Q → Plays Q) ↔ κ ≤ M := by
  constructor
  · intro a
    by_contra! l
    obtain ⟨Q,t,_,f,_⟩ := obstruction l
    exact f (a Q t)
  intro l Q a
  exact plays_iff.mpr ((Bare.otp_le a.1).trans
    (l.trans (R5KFairOrdinary.mass_lt.trans margin).le))

#print axioms plays_iff
#print axioms obstruction
#print axioms global_iff
end R5KWideSeed.Joint
