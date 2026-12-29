import R5BhoPtoTransfer
import R5BhoPtoLower

/-! 内部全称句的两种 WO-PTO 均精确，允许附加原外部模式和有界的 WO 句。 -/
set_option autoImplicit false
namespace R5BhoPto
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Second Raw OmegaY.PTO Ordinal
variable {Γ : Set Formula}

theorem calibration (B : Presentation) (h : Proven arithmeticTruth Γ B)
    (m : ∀ {j : ℕ} (M : Separation B.otp j), ∀ p ∈ Γ, Valid M.W (Definable M.W M.P) p) :
    woPTO aca₀ Γ = epsilonAbove B.otp ∧ woPTO strongBase Γ = epsilonAbove B.otp := by
  have ub : epsilonAbove B.otp ∈ upperBounds (spectrum aca₀ Γ) := by
    rintro _ ⟨T,t,rfl⟩
    exact obstruction pa_correct (omega_otp B) T t m
  have sub : spectrum strongBase Γ ⊆ spectrum aca₀ Γ := by
    rintro _ ⟨T,t,rfl⟩
    exact ⟨T,strong_sub t,rfl⟩
  have bd : BddAbove (spectrum aca₀ Γ) := ⟨_,ub⟩
  have lower : epsilonAbove B.otp ≤ woPTO strongBase Γ := by
    apply nfp_le
    intro n
    obtain ⟨T,_,p,l⟩ := cofinal B h n
    exact l.trans (le_csSup (bd.mono sub) ⟨T,p,rfl⟩)
  have mid : woPTO strongBase Γ ≤ woPTO aca₀ Γ := csSup_le' fun _ p => le_csSup bd (sub p)
  have upper : woPTO aca₀ Γ ≤ epsilonAbove B.otp := csSup_le' ub
  exact ⟨le_antisymm upper (lower.trans mid),le_antisymm (mid.trans upper) lower⟩

theorem single_wo (B : Presentation) :
    woPTO aca₀ {wo B.index} = epsilonAbove B.otp ∧
    woPTO strongBase {wo B.index} = epsilonAbove B.otp := by
  apply calibration (Γ:={wo B.index}) B (Derives.hyp rfl)
  intro j M p hp
  rw [Set.mem_singleton_iff.mp hp]
  exact induction_valid (M.small _ (presented_ranked B le_rfl))

noncomputable def oneBand := Formula.all 0 (.ex 1 (.and (.rel zeroIndex 1 1)
  (.exSet 0 (.exSet 1 (.and (matrix Sentence.body) Sentence.wellFounded)))))

theorem one_closed (s : Bool) (i : ℕ) : ¬ oneBand.free s i := by
  rintro ⟨a,b,h|h⟩
  · exact b h.1 (h.2.elim id id)
  exact closed s i ⟨a,b,h⟩

variable {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

theorem read_one (R : Raw W) (ρ : ℕ → N) (η : ℕ → N → Prop) :
    oneBand.Real W D ρ η ↔ ∀ k, R5KZero.Single W D k := by
  simp only [oneBand,Formula.real_all,Formula.Real,read_matrix _ Sentence.pure,
    Sentence.real_wellFounded,R.zero_graph,Function.update_self,
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),exists_eq_left]
  refine forall_congr' fun k => ?_
  rw [← one R k]
  refine exists_congr fun L => and_congr Iff.rfl (exists_congr fun E =>
    and_congr Iff.rfl (and_congr ?_ Iff.rfl))
  rw [(data R k R.zero L E).real_body,(data R k R.zero L E).real_body]

theorem bottom (t : oneBand ∈ Γ ∨ allBands ∈ Γ) :
    Proven arithmeticTruth Γ R5KZero.whole := by
  apply complete
  intro U _ V E non base hyp
  let m : ModelOf numberTruth V E := ⟨non,base⟩
  obtain ⟨R,_⟩ := (Sentence.raw_of_truth m).raw
  obtain ⟨X,hx⟩ := non
  apply induction_valid
  apply R5KZero.sum_induction m
  rcases t with a|a
  · exact (read_one R _ _).mp (hyp _ a (fun _ => R.zero) (fun _ => X) (fun _ => hx))
  intro k
  apply (one R k).mp
  exact (read_all R _ _).mp (hyp _ a (fun _ => k) (fun _ => X) (fun _ => hx)) k _

def allowed : Set Formula := {p | p = oneBand ∨ p = allBands ∨ p ∈ unionTheory ∨
  ∃ A : Presentation, A.otp ≤ omegaType ∧ p = wo A.index}

theorem upper_model {j : ℕ} (M : Separation omegaType j) :
    ∀ p ∈ allowed, Valid M.W (Definable M.W M.P) p := by
  rintro p (rfl|rfl|a|⟨A,l,rfl⟩)
  · letI := M.inhabited
    have m : ModelOf numberTruth M.W (Definable M.W M.P) :=
      ⟨⟨M.P,Definable.predicate _ _⟩,base_valid truth_correct M
        (R5KZero.exact_type ▸ omega_otp R5KZero.whole)⟩
    obtain ⟨R,_⟩ := (Sentence.raw_of_truth m).raw
    intro ρ η h
    exact (read_one R ρ η).mpr (fun k => (one R k).mp ((read_all R ρ η).mp (realized M ρ η h) k _))
  · exact realized M
  · obtain ⟨k,r,rfl⟩ := Set.mem_iUnion.mp a
    apply fair_sat k M r
    exact ((fixed_fair_lt k r).trans (rho_lt _)).le
  exact induction_valid (M.small _ (presented_ranked A l))

theorem interval (t : oneBand ∈ Γ ∨ allBands ∈ Γ) (s : Γ ⊆ allowed) :
    woPTO aca₀ Γ = epsilonAbove omegaType ∧ woPTO strongBase Γ = epsilonAbove omegaType := by
  rw [← R5KZero.exact_type]
  apply calibration _ (bottom t)
  rw [R5KZero.exact_type]
  exact fun M p h => upper_model M p (s h)

theorem both : woPTO aca₀ {allBands} = epsilonAbove omegaType ∧
    woPTO strongBase {allBands} = epsilonAbove omegaType :=
  interval (.inr rfl) (Set.singleton_subset_iff.mpr (.inr (.inl rfl)))

theorem single : woPTO aca₀ {oneBand} = epsilonAbove omegaType ∧
    woPTO strongBase {oneBand} = epsilonAbove omegaType :=
  interval (.inl rfl) (Set.singleton_subset_iff.mpr (.inl rfl))

theorem adjoin : woPTO aca₀ (insert allBands unionTheory) = epsilonAbove omegaType ∧
    woPTO strongBase (insert allBands unionTheory) = epsilonAbove omegaType := by
  apply interval (.inr (Set.mem_insert _ _))
  rintro p (rfl|a)
  · exact .inr (.inl rfl)
  exact .inr (.inr (.inl a))
end R5BhoPto
