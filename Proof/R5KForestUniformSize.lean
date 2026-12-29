import R5KForestUniformSwitch

/-! 若命中，实际序型为有限前缀与完整给定序的和，仍等于原序型。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace R5KForestUniform
open OneY.PairPTO OneY.PairPTO.ACA Calibration Second Geo OmegaY.PTO Gap
open Thin Reduct GapStudy.Separation Ordinal R5KFullRoute R5KUniformSource
open Nat.Partrec (Code)
open scoped Classical Ordinal

variable {N : Type} {W : ℕ → N → N → Prop} {T U : Presentation}

theorem opened {m e : ℕ} (first : ∀ i, ¬T.lt i m) (h : standard e e e)
    (r : U.lt = refined T (read m e)) : U.otp = T.otp := by
  obtain ⟨t,b,c⟩ := shift h m
  letI := T.wo
  letI := U.wo
  let L := ((· < ·) : Fin t → Fin t → Prop)
  let f : Fin t ⊕ ℕ → ℕ := Sum.elim Fin.val (t + ·)
  have mono (i j) (a : Sum.Lex L T.lt i j) : U.lt (f i) (f j) := by
    rw [r,refined,refineBy]
    cases a with
    | @inl i j l =>
      change T.lt (read m e i.val) (read m e j.val) ∨ _
      exact .inr ⟨(b _ i.isLt).trans (b _ j.isLt).symm,l⟩
    | @inr i j l =>
      left
      change T.lt (read m e (t+i)) (read m e (t+j))
      rwa [c,c]
    | sep i j =>
      simp only [f,Sum.elim_inl,Sum.elim_inr,b _ i.isLt,c]
      by_cases l : T.lt m j
      · exact .inl l
      exact .inr ⟨T.wo.trichotomous m j l (first j),i.isLt.trans_le (Nat.le_add_right t j)⟩
  have onto : Function.Surjective f := by
    intro i
    rcases lt_or_ge i t with l|l
    · exact ⟨.inl ⟨i,l⟩,rfl⟩
    exact ⟨.inr (i-t),Nat.add_sub_of_le l⟩
  let g := RelIso.ofSurjective (RelEmbedding.ofMonotone f mono) onto
  have q := R5KHostForest.omega_le T
  have z : (t : Ordinal.{0}) + T.otp = T.otp := by
    calc
      _ = t + (ω + (T.otp - ω)) := by rw [Ordinal.add_sub_cancel_of_le q]
      _ = T.otp := by rw [← add_assoc,natCast_add_omega0,Ordinal.add_sub_cancel_of_le q]
  exact (type_eq.mpr ⟨g.symm⟩).trans ((type_sum_lex L T.lt).trans
    ((congrArg (· + T.otp) (type_fin t)).trans z))

theorem equal_type (r : T.lt = U.lt) : T.otp = U.otp := by
  letI := T.wo
  letI := U.wo
  exact type_eq.mpr ⟨⟨Equiv.refl _,fun {i j} => by change U.lt i j ↔ T.lt i j; rw [r]⟩⟩

theorem small (r : U.lt = (· < ·)) : U.otp = ω := by
  letI := U.wo
  have e : U.lt ≃r ((· < ·) : ℕ → ℕ → Prop) :=
    ⟨Equiv.refl _,fun {i j} => by change i < j ↔ U.lt i j; rw [r]⟩
  exact (type_eq.mpr ⟨e⟩).trans type_nat_lt

structure Batch (T : Presentation) where
  prog : ℕ → Presentation
  indices : Primrec (fun e => (prog e).index)
  distinct : Function.Injective (fun e => (prog e).index)
  ns : ∀ e, NoSearch (prog e).index
  proof : ∀ e, provable (Declared.ofFull (prog e))
  low : ∀ e, ¬standard e e e → (prog e).lt = (· < ·)
  high : ∀ e, standard e e e → (prog e).otp = T.otp
  before : ∀ e, ∀ i ≤ e, ∀ j ≤ e, (prog e).lt i j ↔ i < j
  tail : ∀ e, standard e e e → ∃ k, ∀ i j, (prog e).lt (k+i) (k+j) ↔ T.lt i j

theorem batch (h : NoSearch T.index) (p : provable (Declared.ofFull T)) : Nonempty (Batch T) := by
  obtain ⟨m,_,u⟩ := T.wo.wf.has_min Set.univ (Set.univ_nonempty)
  obtain ⟨V,d,inj,v⟩ := uniform h p (read_pr m)
  refine ⟨V,d,inj,fun e => (v e).1,fun e => (v e).2.1,fun e a => ((v e).2.2).trans (quiet a T m),
    fun e a => opened (fun i => u i trivial) a (v e).2.2,?_,fun e a => ?_⟩
  · intro e i l j r
    have above (x : ℕ) (g : x ≤ e) : read m e x = m :=
      if_neg (fun w => g.not_gt ((Nat.left_le_pair _ _).trans_lt (Code.evaln_bound w)))
    simp only [(v e).2.2,refined,refineBy,above i l,above j r,T.wo.wf.irrefl.irrefl m,
      false_or,true_and]
  obtain ⟨k,_,g⟩ := shift a m
  refine ⟨k,fun i j => ?_⟩
  rw [(v e).2.2,refined,refineBy,g,g]
  exact or_iff_left fun ⟨w,l⟩ => (Nat.ne_of_lt (Nat.lt_of_add_lt_add_left l)) w

end R5KForestUniform
