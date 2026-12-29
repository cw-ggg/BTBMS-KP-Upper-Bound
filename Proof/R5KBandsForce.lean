import R5KBandsForceScript
set_option autoImplicit false
noncomputable section
namespace R5KBandsForce
open OmegaY.PTO OmegaY.PTO.Gap Ordinal
open R5KFairCompile (D OrderD Inc)
open R5KLowerRestart.FairRun (graph)
open R5KLowerGap (Arena J)
open Thin.HeadClock.NameEval
variable {Q R : Declared.Order} {k : ℕ}

def At (o : OrderD) (Q : Declared.Order) (n : ℕ) :=
  ∃ (W : Type) (A : Arena D W), A.Rules (Inc o) ∧ A.ClosedAt (Inc o) Q 0 ∧
    ∀ p v : D, p < v → graph.edge (J n) p.val v.val →
      ∀ i, ∃ w, A.endAt w = v ∧ A.nums w = {i} ∧ A.pay 9 w

theorem original (o : OrderD) (pr : Original.proves k R) (h : Q.full.otp + omega0 ≤ R.full.otp) :
    At o Q (k+16) := by
  obtain ⟨_,a⟩ := Aux.Script.interpret (Schedule.elementary k) (Schedule.promotes k)
  exact scriptAt o h (Aux.transfer a pr)

theorem padded (h : Q.otp < b (k+1)) : Q.full.otp + omega0 < b (k+1) := by
  rw [← Final.scale_eq seven k] at h ⊢
  have f := Fair.scale_fixed k
  have p := isPrincipal_add_omega0_opow (scale k)
  rw [f] at p
  have z : 0 < scale k := (opow_pos _ omega0_pos).trans_eq f
  have a : omega0 ≤ scale k := by
    simpa [f] using (isNormal_opow one_lt_omega0).strictMono.monotone
      (Order.one_le_iff_pos.mpr z : 1 ≤ scale k)
  have lt : omega0 < scale k := by
    simpa [f] using (isNormal_opow one_lt_omega0).strictMono (one_lt_omega0.trans_le a)
  exact p ((R5KFairLevels.padding Q).trans_lt (p lt h)) lt

theorem seed (o : OrderD) (h : Q.otp < b (k+1)) : At o Q (k+17) := by
  obtain ⟨_,⟨j,rfl⟩,l,_⟩ := (fixed_fair_lub k).exists_between (padded h)
  obtain ⟨R,pr,u⟩ := Original.lower_witness k j
  exact original o pr (l.le.trans (u.trans R.bound))

theorem script (o : OrderD) (h : Q.otp < omegaType) : graph.Script o Q := by
  obtain ⟨_,⟨k,rfl⟩,l,_⟩ := (seeds_cofinal 1).exists_between h
  obtain ⟨W,A,r,c,t⟩ := seed o l
  exact ⟨W,A,r,k+17,0,c,t⟩

#print axioms seed
#print axioms script
end R5KBandsForce
