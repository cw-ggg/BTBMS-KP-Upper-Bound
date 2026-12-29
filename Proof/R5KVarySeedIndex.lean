import R5KVarySeedBlocks
/-! Support-parametric form of the strip construction of R5KNextHead. -/
set_option autoImplicit false
noncomputable section
namespace R5KVarySeed.Strip
open R5KLowerRestart R5KLowerRestart.Inner Ordinal
open R5KFairOverflow (Forest Low Root lowAppend append)
open R5KFairOverflow.Deep (Branch node gap Clear clear theta level normal pos fix first)
open R5KFairSpan (trace head tower scanHigh unshift)
open R5KLowerPrice.Bridge (blocks_next suffix shape RowAt)
open R5KFairLevels (O)
variable {r j i c t : ℕ} {U V W : Word} {R A Q P B : Row} {n m : Forest (r+2)}

open R5KFairOverflow (omegaLt)
open R5KFairOverflow.Deep (mono thetaOne nextLeast)

noncomputable def E := deriv (fun x : O => omega0 ^ x)
noncomputable def advance (j : ℕ) (x : O) := E ((j : O) + x)

variable {x y z : O} {P Q : Forest (r+2)}

theorem normalE : Order.IsNormal E := isNormal_deriv _
theorem normalAdvance (j : ℕ) : Order.IsNormal (advance j) := normalE.comp (isNormal_add_right _)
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

theorem advanceZero : advance j 0 = theta (j+1) := by rw [advance,add_zero,finite]

theorem towers (h : y < advance j (Order.succ x)) :
    ∃ k, y < tower k (advance j x + advance j x) := by
  let f := fun a : O => omega0 ^ a
  let z := advance j x + advance j x
  have p : 0 < advance j x := omega0_pos.trans (large _)
  have a : advance j x < z := by simpa [z] using add_lt_add_right p (advance j x)
  have b : z ≤ nfp f z := le_nfp f z
  have e : advance j (Order.succ x) ≤ nfp f z := by
    have eq : (↑j : O) + Order.succ x = Order.succ ((j : O) + x) := (add_assoc _ _ 1).symm
    rw [advance,eq,E,deriv_succ]
    exact nfp_le_fp (isNormal_opow one_lt_omega0).strictMono.monotone
      (Order.succ_le_iff.mpr (a.trans_le b)) (nfp_fp (isNormal_opow one_lt_omega0) z).le
  obtain ⟨k,l⟩ := lt_nfp_iff.mp (h.trans_le e)
  have it (m : ℕ) : tower m z = f^[m] z := by
    induction m with
    | zero => rfl
    | succ m ih => rw [tower,Function.iterate_succ_apply',ih]
  exact ⟨k,(it k).symm ▸ l⟩

theorem stripGrowth (j : ℕ) (h : Growth P x) : Growth (strip j P) (advance j x) := by
  induction h with
  | zero => rw [advanceZero]; exact base r (j+1) _
  | up s _ ih =>
    choose f lo g using stackGrowth ih
    apply Growth.lim (limitE _) f _ (fun k => .via (unfoldStrip s k) (g k))
    intro x l
    obtain ⟨k,e⟩ := towers l
    exact ⟨k,e.trans_le (lo k)⟩
  | via s _ ih =>
    apply Growth.via (Step.node (j+1) _) ih
    exact fun len pos _ _ => s len pos le_rfl (clear len)
  | lim l f cof _ ih =>
    refine .lim (limitE _) (fun n => advance j (f n)) ?_ ih
    intro y lt
    obtain ⟨z,a,b⟩ := ((normalAdvance j).lt_iff_exists_lt l).mp lt
    obtain ⟨n,q⟩ := cof z a
    exact ⟨n,b.trans ((normalAdvance j).strictMono q)⟩

#print axioms stripGrowth

end R5KVarySeed.Strip
