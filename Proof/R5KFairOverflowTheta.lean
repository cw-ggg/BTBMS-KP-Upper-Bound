import R5KFairOverflowPath
set_option autoImplicit false
noncomputable section
namespace R5KFairOverflow.Deep
open Ordinal
open R5KFairLevels (O)

noncomputable def bump (a x : O) : O := a * omega0 ^ x
noncomputable def theta : ℕ → O
  | 0 => 1
  | j+1 => nfp (bump (theta j)) 0
noncomputable def level (j n : ℕ) : O := (bump (theta j))^[n] 0

variable {j n : ℕ} {x a : O}

theorem normal (p : 0 < a) : Order.IsNormal (bump a) :=
  (isNormal_mul_right p).comp (isNormal_opow one_lt_omega0)

theorem pos (j : ℕ) : 0 < theta j := by
  induction j with
  | zero => exact one_pos
  | succ j ih =>
    exact iterate_lt_nfp (normal ih).strictMono (by simpa [bump] using ih : 0 < bump (theta j) 0) 0

theorem levelLt (j n : ℕ) : level j n < theta (j+1) :=
  iterate_lt_nfp (normal (pos j)).strictMono (by simp [bump,pos]) n

theorem first (j : ℕ) : level j 1 = theta j := by simp [level,bump]

theorem mono : StrictMono theta := strictMono_nat_of_lt_succ fun j =>
  (first j).symm.trans_lt (levelLt j 1)

theorem nextLevel (j n : ℕ) : level j (n+1) = theta j * omega0 ^ level j n := by
  rw [level,Function.iterate_succ_apply']; rfl

theorem levelMono (j : ℕ) : StrictMono (level j) := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n with
  | zero => rw [first]; exact pos j
  | succ n ih => rw [nextLevel j n,nextLevel j (n+1)]; exact (normal (pos j)).strictMono ih

theorem cof (l : x < theta (j+1)) : ∃ n, x < level j (n+1) := by
  rw [theta,lt_nfp_iff] at l
  obtain ⟨n,h⟩ := l
  exact ⟨n,h.trans (levelMono j (Nat.lt_succ_self n))⟩

theorem limit (j : ℕ) : Order.IsSuccLimit (theta (j+1)) := by
  refine Ordinal.isSuccLimit_iff.mpr ⟨(pos _).ne',Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
  intro x lt
  obtain ⟨n,l⟩ := cof lt
  exact (Order.succ_le_iff.mpr l).trans_lt (levelLt _ _)

theorem fix (j : ℕ) : omega0 ^ theta (j+1) = theta (j+1) := by
  have l : 1 ≤ theta j := mono.monotone (Nat.zero_le _)
  have u : bump (theta j) (theta (j+1)) = theta (j+1) := nfp_fp (normal (pos j)) 0
  apply le_antisymm _ ((isNormal_opow one_lt_omega0).strictMono.id_le _)
  have t := mul_le_mul_left l (omega0 ^ theta (j+1))
  rw [one_mul] at t
  exact t.trans_eq u

theorem nextLeast (l : theta j < x) (e : omega0 ^ x = x) : theta (j+1) ≤ x := by
  have t : theta j + x = x := by
    have a := (isPrincipal_add_omega0_opow x).add_eq_right (l.trans_eq e.symm)
    rwa [e] at a
  apply nfp_le_fp (normal (pos j)).strictMono.monotone bot_le
  have m : theta j ≤ omega0 ^ theta j := (isNormal_opow one_lt_omega0).strictMono.id_le _
  have p := mul_le_mul_left m (omega0 ^ x)
  rw [← opow_add,t,e] at p
  rwa [bump,e]

theorem thetaOne : theta 1 = eps := by
  have e : bump 1 = fun x => omega0 ^ x := by funext x; simp [bump]
  simp [theta,e,eps]

theorem nextSpec (j : ℕ) : IsLeast {x : O | theta j < x ∧ omega0 ^ x = x} (theta (j+1)) :=
  ⟨⟨mono (Nat.lt_succ_self _),fix _⟩,fun _ h => nextLeast h.1 h.2⟩

/-- Iterating a level along a finite path incurs no cost for unselected columns. -/
theorem pathGrowth {k : ℕ} (base : ∀ F : Forest k, Growth (node j F) (theta j))
    (n : ℕ) : Growth (path k j n) (level j n) := by
  induction n with
  | zero => exact .zero
  | succ n ih =>
    rw [nextLevel,path]
    apply power (pos j) base
    simpa only [zero_add] using (Growth.zero (P:=gap k)).add ih

theorem base (k j : ℕ) : ∀ F : Forest k, Growth (node j F) (theta j) := by
  induction j with
  | zero => exact fun F => ofHeight (treeOne F)
  | succ j ih =>
    intro F
    exact .lim (limit j) (fun n => level j (n+1)) (fun _ l => cof l)
      (fun n => .via (toPath n) (pathGrowth ih (n+1)))

theorem grow {k : ℕ} {F : Forest k} (j : ℕ) (h : Growth F x) :
    Growth (node j F) (theta j * omega0 ^ x) := power (pos j) (base k j) h

#print axioms nextSpec
#print axioms grow
end R5KFairOverflow.Deep
