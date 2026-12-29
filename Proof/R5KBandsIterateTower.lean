import R5KBandsIterateRoot
import R5KClosure

/-! 按首坐标作超限迭代。有限级与 OrdinalBridge.level 严格对齐。 -/
set_option autoImplicit false
noncomputable section
namespace R5KBandsIterate
open R5KLowerRestart R5KLowerRestart.FairRun OmegaY.PTO R5KFullRoute Ordinal OneY.PairPTO
open R5KPriceRanks.Moving (C val)
open OrdinalBridge (level level_succ level_one diagonalRank diagonal_sup)

abbrev O := Ordinal.{0}

noncomputable def tower (θ : O) : O → O :=
  if θ = 0 then epsilonAbove else
    fun x => ⨆ i : Set.Iio θ, ⨆ n : ℕ, (tower i.val)^[n] x
termination_by θ
decreasing_by exact i.property

theorem zero : tower 0 = epsilonAbove := by rw [tower,if_pos rfl]

theorem pos_eq {θ : O} (h : θ ≠ 0) (a : O) :
    tower θ a = ⨆ i : Set.Iio θ, ⨆ n : ℕ, (tower i.val)^[n] a := by rw [tower,if_neg h]

theorem monoArg (θ : O) : Monotone (tower θ) := by
  induction θ using WellFoundedLT.induction with
  | ind θ ih =>
    by_cases h : θ = 0
    · rw [h,zero]
      exact fun _ _ l => epsilonAbove_le (l.trans_lt (epsilonAbove_lt _)) (epsilonAbove_fixed _)
    intro x y l
    rw [pos_eq h,pos_eq h]
    apply Ordinal.iSup_le
    intro i
    refine le_trans ?_ (Ordinal.le_iSup _ i)
    exact Ordinal.iSup_le fun n => ((ih _ i.property).iterate n l).trans (Ordinal.le_iSup _ n)

theorem step {θ γ : O} (h : γ < θ) (n : ℕ) (x : O) : (tower γ)^[n] x ≤ tower θ x := by
  rw [pos_eq h.ne_bot]
  exact (Ordinal.le_iSup (fun k : ℕ => (tower γ)^[k] x) n).trans (Ordinal.le_iSup _ (⟨γ,h⟩ : Set.Iio θ))

theorem growth (θ x : O) : x < tower θ x := by
  by_cases h : θ = 0
  · rw [h,zero]; exact epsilonAbove_lt _
  have l := step (bot_lt_iff_ne_bot.mpr h : 0 < θ) 1 x
  change (tower 0)^[1] x ≤ tower θ x at l
  rw [zero,Function.iterate_one] at l
  exact (epsilonAbove_lt _).trans_le l

theorem index (x : O) : StrictMono (fun θ => tower θ x) := by
  intro γ θ h
  exact (growth γ (tower γ x)).trans_le (step h 2 x)

theorem next (γ x : O) : tower (Order.succ γ) x = ⨆ n : ℕ, (tower γ)^[n] x := by
  refine le_antisymm ?_ (Ordinal.iSup_le fun n => step (Order.lt_succ γ) n x)
  rw [pos_eq (Order.lt_succ γ).ne_bot]
  apply Ordinal.iSup_le
  intro i
  apply Ordinal.iSup_le
  intro n
  refine le_trans ?_ (Ordinal.le_iSup _ n)
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ((monoArg _ ) ih).trans ((index _).monotone (Order.lt_succ_iff.mp i.property))

theorem finite (n : ℕ) : tower n = level n := by
  induction n with
  | zero => rw [Nat.cast_zero,zero]; rfl
  | succ n ih =>
    funext x
    rw [Nat.cast_succ,show (n : O) + 1 = Order.succ (n : O) from rfl,next,ih,level_succ]

theorem diagonal (x : O) : tower omega0 x = diagonalRank x := by
  rw [diagonal_sup]
  refine le_antisymm ?_ (Ordinal.iSup_le fun n => ?_)
  · rw [pos_eq omega0_pos.ne']
    apply Ordinal.iSup_le
    rintro ⟨i,l⟩
    obtain ⟨k,rfl⟩ := lt_omega0.mp l
    apply le_trans _ (Ordinal.le_iSup _ (k+1))
    rw [level_succ,← finite]
  rw [← finite]; exact ((index x) (natCast_lt_omega0 n)).le
end R5KBandsIterate
