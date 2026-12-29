import R5KNextHeadBlocks
set_option autoImplicit false
noncomputable section
namespace R5KNextHead
open R5KFairOverflow R5KFairOverflow.Deep Ordinal
open R5KFairLevels (O)
open R5KFairSpan (tower)
open R5KFairCheckpoint (Pattern Rise)

noncomputable def E := deriv (fun x : O => omega0 ^ x)
noncomputable def advance (x : O) := E ((2 : ℕ) + x)

variable {x y z : O} {P Q : Pattern 2}

theorem normalE : Order.IsNormal E := isNormal_deriv _
theorem normalAdvance : Order.IsNormal advance := normalE.comp (isNormal_add_right _)
theorem fixedE (x : O) : omega0 ^ E x = E x := deriv_fp (isNormal_opow one_lt_omega0) _

theorem finite (n : ℕ) : E n = theta (n+1) := by
  induction n with
  | zero => rw [Nat.cast_zero,thetaOne,E,deriv_zero_right]; rfl
  | succ n ih =>
    rw [R5KFairCompile.castNext]
    apply le_antisymm
    · rw [E,deriv_succ]
      apply nfp_le_fp (isNormal_opow one_lt_omega0).strictMono.monotone _ (fix _).le
      exact Order.succ_le_iff.mpr (ih.trans_lt (mono (Nat.lt_succ_self _)))
    · exact nextLeast (ih.symm.trans_lt (normalE.strictMono (Order.lt_succ _))) (fixedE _)

theorem large (x : O) : omega0 < E x :=
  omegaLt.trans_le (thetaOne.symm.trans_le ((finite 0).symm.trans_le
    (normalE.strictMono.monotone (by simp))))

theorem limitE (x : O) : Order.IsSuccLimit (E x) := by
  have p := isPrincipal_add_omega0_opow (E x)
  rw [fixedE] at p
  refine Ordinal.isSuccLimit_iff.mpr ⟨(omega0_pos.trans (large x)).ne',
    Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
  exact fun _ l => p l (one_lt_omega0.trans (large x))

theorem advanceZero : advance 0 = theta 3 := by rw [advance,add_zero,finite]

theorem towers (h : y < advance (Order.succ x)) :
    ∃ k, y < tower k (advance x + advance x) := by
  let f := fun a : O => omega0 ^ a
  let z := advance x + advance x
  have p : 0 < advance x := omega0_pos.trans (large _)
  have a : advance x < z := by simpa [z] using add_lt_add_right p (advance x)
  have b : z ≤ nfp f z := le_nfp f z
  have e : advance (Order.succ x) ≤ nfp f z := by
    have eq : (↑(2 : ℕ) : O) + Order.succ x = Order.succ ((2 : ℕ) + x) := (add_assoc _ _ 1).symm
    rw [advance,eq,E,deriv_succ]
    exact nfp_le_fp (isNormal_opow one_lt_omega0).strictMono.monotone
      (Order.succ_le_iff.mpr (a.trans_le b)) (nfp_fp (isNormal_opow one_lt_omega0) z).le
  obtain ⟨k,l⟩ := lt_nfp_iff.mp (h.trans_le e)
  have it (m : ℕ) : tower m z = f^[m] z := by
    induction m with
    | zero => rfl
    | succ m ih => rw [tower,Function.iterate_succ_apply',ih]
  exact ⟨k,(it k).symm ▸ l⟩

theorem stripGrowth (h : Rise 2 P x) : Growth (strip P) (advance x) := by
  induction h with
  | zero => rw [advanceZero]; exact Deep.base 0 3 _
  | up s _ ih =>
    choose f lo g using stackGrowth ih
    apply Growth.lim (limitE _) f _ (fun k => .via (unfoldStrip s k) (g k))
    intro x l
    obtain ⟨k,e⟩ := towers l
    exact ⟨k,e.trans_le (lo k)⟩
  | via s _ ih =>
    apply Growth.via (Step.node 3 _) ih
    exact fun len pos _ _ => s len pos
  | lim l f cof _ ih =>
    refine .lim (limitE _) (fun n => advance (f n)) ?_ ih
    intro y lt
    obtain ⟨z,a,b⟩ := (normalAdvance.lt_iff_exists_lt l).mp lt
    obtain ⟨n,q⟩ := cof z a
    exact ⟨n,b.trans (normalAdvance.strictMono q)⟩
#print axioms stripGrowth
end R5KNextHead
