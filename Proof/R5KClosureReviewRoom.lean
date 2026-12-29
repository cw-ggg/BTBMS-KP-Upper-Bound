import R5KClosureReviewOrder

/-! 将 R5KClosure.room 的副本估计推广到指定标签映射。各分支共用根上界。 -/
set_option autoImplicit false
namespace R5KClosureReview
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Geo Ordinal R5KClosure
open scoped Ordinal
noncomputable section
variable {L E : R5KClosure.Rel}
variable [IsWellOrder ℕ L] [IsWellOrder ℕ (tree E)]

def enough (φ : ℕ → ℕ) (L E : R5KClosure.Rel) [IsWellOrder ℕ L] (x : ℕ) (α : Ordinal.{0}) :=
  ∀ a, typein L a < α → ∀ m : ℕ, ∃ d, m < d ∧ lab d = φ a ∧
    ∀ i, len x = i+1 → E d (digit x i)

/-- An ordinal floor for a cone increases by ω^α at its root. -/
theorem room (φ : ℕ → ℕ) (copies : ∀ a b t, lab b = φ t → L a t → ∀ m, ∃ d, m < d ∧ lab d = φ a ∧ E d b)
    (α : Ordinal.{0}) (cap : α ≤ type L) (x : ℕ) (v : valid E x) (h : enough φ L E x α)
    (β : Ordinal.{0}) (floor : ∀ y, valid E y → Ext x y → β ≤ typein (tree E) y) :
    β + ω ^ α ≤ Order.succ (typein (tree E) x) := by
  induction α using WellFoundedLT.induction generalizing x β with
  | ind α ih =>
    by_cases z : α = 0
    · rw [z,opow_zero,← Order.succ_eq_add_one]
      exact Order.succ_le_succ (floor x v ⟨le_rfl,fun _ _ => rfl⟩)
    apply (Ordinal.add_le_iff (opow_ne_zero _ omega0_ne_zero)).mpr
    intro o l
    obtain ⟨γ,g,n,u⟩ := (lt_omega0_opow z).mp l
    obtain ⟨a,rfl⟩ := typein_surj L (g.trans_le cap)
    have many (j : ℕ) : ∃ m : ℕ, ∀ y, valid E y → Ext x y → len x < len y →
        m < digit y (len x) → β + ω ^ typein L a * (j : Ordinal) ≤ typein (tree E) y := by
      induction j with
      | zero => exact ⟨0,fun y vy t _ _ => by simpa using floor y vy t⟩
      | succ j prev =>
        obtain ⟨m,q⟩ := prev
        obtain ⟨d,md,da,de⟩ := h a g m
        obtain ⟨w,wx,wl,wd,vw⟩ := append v de
        have hw : enough φ L E w (typein L a) := by
          intro b ba r
          obtain ⟨c,rc,cb,cd⟩ := copies b d a da (by exact (typein_lt_typein L).mp ba) r
          refine ⟨c,rc,cb,fun i ei => ?_⟩
          rw [show i = len x by omega,wd];exact cd
        have f := ih _ g (typein_lt_type _ _).le w vw hw (β + ω ^ typein L a * (j : Ordinal)) (by
          intro y vy wy
          have ly := wy.1
          exact q y vy ⟨wx.1.trans ly,fun i hi =>
            (wy.2 _ (hi.trans_le wx.1)).trans (wx.2 _ hi)⟩ (by omega)
            (by rw [wy.2 _ (by omega),wd];exact md))
        refine ⟨d,fun y vy xy ly dy => ?_⟩
        rw [Nat.cast_succ,mul_add_one,← add_assoc]
        exact f.trans (Order.succ_le_iff.mpr ((typein_lt_typein _).mpr
          (.inr ⟨vw,vy,.inl ⟨len x,by omega,ly,fun i hi =>
            (wx.2 i hi).trans (xy.2 i hi).symm,wd.trans_lt dy⟩⟩)))
    obtain ⟨m,q⟩ := many n
    obtain ⟨d,md,_,de⟩ := h a g m
    obtain ⟨w,wx,wl,wd,vw⟩ := append v de
    have lt : tree E w x := .inr ⟨vw,v,.inr ⟨wx.2,.inl (by omega)⟩⟩
    exact (add_lt_add_right u _).trans_le ((q w vw wx (by omega) (by rwa [wd])).trans
      (((typein_lt_typein _).mpr lt).le.trans (Order.le_succ _)))

theorem power (φ : ℕ → ℕ) (copies : ∀ a b t, lab b = φ t → L a t → ∀ m, ∃ d, m < d ∧ lab d = φ a ∧ E d b) :
    ω ^ type L ≤ Order.succ (typein (tree E) 0) := by
  have z : len 0 = 0 := rfl
  have p : enough φ L E 0 (type L) := by
    intro a _ m
    exact ⟨Nat.pair (φ a) (m+1),Nat.lt_of_succ_le (Nat.right_le_pair _ _),by simp [lab],
      fun _ e => False.elim (by omega)⟩
  have h := R5KClosureReview.room φ copies _ le_rfl 0 (by intro i l;omega) p 0 (fun _ _ _ => bot_le)
  rwa [zero_add] at h

end
end R5KClosureReview
