import R5KBandsIterateCarry

/-! 各高档的移动根再次支持整套超限迭代。 -/
set_option autoImplicit false
noncomputable section
namespace R5KBandsIterate
open R5KLowerRestart R5KLowerRestart.FairRun OmegaY.PTO OmegaY.Keys R5KFullRoute Ordinal
open R5KPriceRanks.Moving (C val)
variable {x y θ γ : O} {k : ℕ} {p E t : C}

noncomputable def lift (f : O → O) (θ : O) : O → O :=
  if θ = 0 then f else fun x => ⨆ i : Set.Iio θ, ⨆ n : ℕ, (lift f i.val)^[n] x
termination_by θ
decreasing_by exact i.property

def diagonalStep (f : O → O) (x : O) := lift f x x

def tier (k : ℕ) : O → O := Nat.rec limit
  (fun _ f x => ⨆ n : ℕ, (diagonalStep f)^[n] x) k

def reach (x : O) := ⨆ k : ℕ, tier k x

theorem level_step (f : O → O) (h : γ < θ) (n : ℕ) (x : O) : (lift f γ)^[n] x ≤ lift f θ x := by
  rw [lift.eq_def f θ,if_neg (show θ ≠ 0 from h.ne_bot)]
  exact (Ordinal.le_iSup (fun j : ℕ => (lift f γ)^[j] x) n).trans
    (Ordinal.le_iSup _ (⟨γ,h⟩ : Set.Iio θ))

theorem first_le (f : O → O) (θ x : O) : f x ≤ lift f θ x := by
  by_cases h : θ = 0
  · rw [h,lift,if_pos rfl]
  have u := level_step f (bot_lt_iff_ne_bot.mpr h : 0 < θ) 1 x
  change (lift f 0)^[1] x ≤ lift f θ x at u
  rwa [lift.eq_def f 0,if_pos rfl,Function.iterate_one] at u

theorem tier_grows (k : ℕ) (x : O) : x < tier k x := by
  induction k with
  | zero => exact phase_grows 0 _
  | succ k ih => exact Ordinal.lt_iSup_iff.mpr ⟨1,ih.trans_le (first_le (tier k) x x)⟩

theorem upward (k : ℕ) (x : O) : diagonalStep (tier k) x < tier (k+1) x := by
  apply Ordinal.lt_iSup_iff.mpr
  exact ⟨2,(tier_grows k _).trans_le (first_le _ _ _)⟩

theorem bigger (k : ℕ) (x : O) : tier k x < reach x :=
  Ordinal.lt_iSup_iff.mpr ⟨k+1,(first_le _ _ _).trans_lt (upward k x)⟩

theorem phase_mono (k : ℕ) : Monotone (phase k) := by
  induction k with
  | zero =>
    intro x y h
    exact Ordinal.iSup_le fun n => ((cross_strict.monotone.iterate n) h).trans (Ordinal.le_iSup _ n)
  | succ k ih =>
    intro x y h
    exact Ordinal.iSup_le fun n => ((ih.iterate n) h).trans (Ordinal.le_iSup _ n)

theorem finite_phase (k : ℕ) (x : O) : phase k x ≤ lift limit k x := by
  induction k generalizing x with
  | zero => rw [Nat.cast_zero,lift,if_pos rfl]; exact le_rfl
  | succ k ih =>
    apply Ordinal.iSup_le
    intro n
    refine le_trans ?_ (level_step limit (Nat.cast_lt.mpr (Nat.lt_succ_self k)) n x)
    induction n with
    | zero => exact le_rfl
    | succ n w =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact ((phase_mono k) w).trans (ih _)

theorem improves (m : omega0 ≤ x) : envelope x < tier 1 x := by
  apply lt_of_le_of_lt _ (upward 0 x)
  apply Ordinal.iSup_le
  intro k
  exact (finite_phase k x).trans (level_step limit ((natCast_lt_omega0 k).trans_le m) 1 x)

theorem Anchor.down (h : Anchor (k+1) t p E) : Anchor k p p E :=
  ⟨le_rfl,h.2.lower fair (R5KPriceRanks.Moving.legal ((axis_fits _ _ _).mpr le_rfl))
    (R5KPriceRanks.Moving.cheaper (.inl (Nat.lt_succ_self _)))⟩

def pulse (f : O → O) (x : O) := ⨆ n : ℕ, (diagonalStep f)^[n] x

def CanDrop (R : C → C → C → Prop) := ∀ {t p E s z : C}, R t p E → s < t → z < p →
  ∃ w < p, R s w p ∧ z < w

variable {R : C → C → C → Prop}

theorem CanDrop.raise (d : CanDrop R) (o : OrderD) (f : O → O)
    (base : ∀ {u v w : C}, R u v w → ∀ x < pos o v, f x ≤ pos o v)
    (h : R t p E) (l : x < pos o p) : lift f (pos o t) x ≤ pos o p := by
  letI := o
  induction t using WellFoundedLT.induction generalizing p E x with
  | ind t ih =>
    by_cases b : pos o t = 0
    · rw [b,lift,if_pos rfl]; exact base h _ l
    rw [lift.eq_def f (pos o t),if_neg b]
    apply Ordinal.iSup_le
    rintro ⟨γ,a⟩
    obtain ⟨s,e⟩ := name o (a.trans (under o t))
    have st := (inc o).lt_iff_lt.mp (e.trans_lt a)
    apply Ordinal.iSup_le
    intro n
    suffices (lift f γ)^[n] x < pos o p from this.le
    induction n with
    | zero => exact l
    | succ n v =>
      obtain ⟨z,u⟩ := name o (v.trans (under o p))
      obtain ⟨w,r,g,j⟩ := d h st ((inc o).lt_iff_lt.mp (u.trans_lt v))
      rw [Function.iterate_succ_apply',← u,← e]
      exact (ih s st g (inc o j)).trans_lt (inc o r)

theorem CanDrop.pulse_bound (d : CanDrop R) (o : OrderD) (f : O → O)
    (base : ∀ {u v w : C}, R u v w → ∀ x < pos o v, f x ≤ pos o v)
    (h : R p p E) (l : x < pos o p) : pulse f x ≤ pos o p := by
  apply Ordinal.iSup_le
  intro n
  suffices (diagonalStep f)^[n] x < pos o p from this.le
  induction n with
  | zero => exact l
  | succ n t =>
    rw [Function.iterate_succ_apply']
    obtain ⟨s,e⟩ := name o (t.trans (under o p))
    have sp := (inc o).lt_iff_lt.mp (e.trans_lt t)
    obtain ⟨w,r,g,j⟩ := d h sp sp
    rw [← e]
    exact (d.raise o _ base g (inc o j)).trans_lt (inc o r)

end R5KBandsIterate
