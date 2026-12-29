import R5KBandsForceMerge
set_option autoImplicit false
noncomputable section
namespace R5KBandsForce
open OmegaY.PTO OmegaY.PTO.Gap Ordinal R5KWorlds
open Thin.HeadClock.NameEval
open R5KFairCompile (D OrderD Inc)
open R5KLowerGap (Valuation Arena J)
open R5KLowerRestart.FairRun (graph)
variable {Q : Declared.Order} {i : ℕ} {x y : Ordinal.{0}}

theorem large (k : ℕ) : omega0 < b (k+1) := by
  rw [← Final.scale_eq seven k]
  have f := Fair.scale_fixed k
  have z : 0 < scale k := (opow_pos _ omega0_pos).trans_eq f
  have a : omega0 ≤ scale k := by
    simpa [f] using (isNormal_opow one_lt_omega0).strictMono.monotone
      (Order.one_le_iff_pos.mpr z : 1 ≤ scale k)
  simpa [f] using (isNormal_opow one_lt_omega0).strictMono (one_lt_omega0.trans_le a)

theorem addSmall (a : x < omegaType) (b' : y < omegaType) : x + y < omegaType := by
  obtain ⟨_,⟨k,rfl⟩,m,l⟩ := (seeds_cofinal 1).exists_between (max_lt a b')
  have p := isPrincipal_add_omega0_opow (scale k)
  rw [Fair.scale_fixed,Final.scale_eq seven] at p
  exact (p (max_lt_iff.mp m).1 (max_lt_iff.mp m).2).trans_le l

theorem omegaLt : omega0 < omegaType :=
  (large 0).trans_le ((seeds_cofinal 1).1 ⟨0,rfl⟩)

theorem full (h : Q.otp ≤ omegaType) : Q.full.otp ≤ omegaType := by
  have a : IsPrincipal (fun a b => a+b) omegaType := fun _ _ => addSmall
  exact (R5KFairLevels.padding Q).trans ((add_le_add le_rfl h).trans_eq (a.add_eq_right omegaLt))

theorem atPoint (o : OrderD) (h : rank Q i < omegaType) : Point o Q i := by
  obtain ⟨_,⟨k,rfl⟩,l,_⟩ := (seeds_cofinal 1).exists_between (addSmall h omegaLt)
  obtain ⟨_,⟨j,rfl⟩,t,_⟩ := (fixed_fair_lub k).exists_between l
  obtain ⟨R,pr,u⟩ := Original.lower_witness k j
  obtain ⟨_,a⟩ := Aux.Script.interpret (Schedule.elementary (k+1)) (Schedule.promotes (k+1))
  exact localPoint o (t.le.trans (u.trans R.bound)) (Aux.transfer a pr)

theorem endpoint (o : OrderD) (h : Q.otp ≤ omegaType) : At o Q 1 := by
  letI := Q.full.wo
  exact merge fun i => atPoint o ((typein_lt_type Q.full.lt i).trans_le (full h))

theorem through (o : OrderD) (h : Q.otp ≤ omegaType) : graph.Script o Q := by
  obtain ⟨W,A,r,c,t⟩ := endpoint o h
  exact ⟨W,A,r,1,0,c,t⟩

#print axioms endpoint
#print axioms through
end R5KBandsForce
