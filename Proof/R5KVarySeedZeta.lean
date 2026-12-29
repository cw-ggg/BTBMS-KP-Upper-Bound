import R5KVarySeedTower
set_option autoImplicit false
noncomputable section
namespace R5KVarySeed.Strip
open R5KLowerRestart R5KLowerRestart.Inner R5KLowerRestart.FairRun R5KLowerGap Ordinal
open R5KFairCompile (D OrderD Inc)
open R5KFairLevels (O)
open Game (Force)
open OmegaY.PTO.Gap
variable {b n : ℕ} {x z : D} {y : X} {α : O} {Q : Declared.Order}

theorem interval (o : OrderD) (e : graph.edge (J (n+1)) x.val y) (l : z < x) :
    Inc o z + stage n ≤ Inc o x := by
  apply le_of_not_gt
  intro low
  have lim : Order.IsSuccLimit (stage n) := by rw [stage,eqHeight]; exact limitE _
  obtain ⟨a,k,u⟩ := ((isNormal_add_right (Inc o z)).lt_iff_exists_lt lim).mp low
  obtain ⟨j,v⟩ := finiteCof k
  let i := 2*(n+1)+j
  obtain ⟨f,h⟩ := supply e i
  obtain ⟨F,W,g,r,m⟩ := nest (n:=n) (j:=j) (r:=4) (i:=i) (by unfold i; omega) 0
  have hist := ladder_history i (0+(n+1))
  rw [r] at hist
  have gain := g.real (by simp [ladder]) (Nat.succ_pos _) m hist (by rw [ladder_key])
    (R5KVarySeed.unit o i _) one_pos
  rw [← r,ladder_key,Nat.zero_add,opow_height,one_mul] at gain
  apply (u.trans ((isNormal_add_right _).strictMono v)).not_ge
  apply gain.bound (x:=x) (y:=y) h ((closed_J _).mono (Nat.zero_le _)) le_rfl _ z l
  rw [cost_J]; exact e

theorem common (o : OrderD) (z : D) (l : z < graph.a) : Inc o z + zeta ≤ Inc o graph.a := by
  apply le_of_not_gt
  intro low
  have lim : Order.IsSuccLimit zeta := zetaFixed ▸ limitE zeta
  obtain ⟨a,k,u⟩ := ((isNormal_add_right (Inc o z)).lt_iff_exists_lt lim).mp low
  obtain ⟨n,v⟩ := cofinal k
  exact (u.trans ((isNormal_add_right _).strictMono v)).not_ge
    (interval (n:=n) (y:=FairRun.b) o (Route.weaken (P:=route) (q:=top) graph.initial
      (Price.rung_fits _ 0) (between _).1 (between _).2.le) l)

theorem localBound (ac : Acc BTBMS.Std.lt tip) : zeta < rho ac := by
  letI := order ac
  obtain ⟨_,v,_,l,_⟩ := graph.pair 0
  have bound := common (order ac) v l
  exact (le_add_self.trans bound).trans_lt ((typein_lt_type _ graph.a).trans_le (fits ac))

theorem ordinary (o : IsWellOrder BTBMS.Std BTBMS.Std.lt) :
    letI := o
    zeta < typein BTBMS.Std.lt tip ∧ typein BTBMS.Std.lt tip < typein BTBMS.Std.lt fourth ∧
    typein BTBMS.Std.lt fourth < type BTBMS.Std.lt := by
  letI := o
  exact ⟨(localBound (o.wf.apply tip)).trans_eq (rank_eq o),
    (typein_lt_typein _).mpr star_lt,typein_lt_type _ fourth⟩

theorem finiteForce (h : Force (J b) α) (p : 0 < α) (n j : ℕ) :
    Force (J (b+(n+1))) (α * height n j) := by
  let i := 2*(n+1)+j
  obtain ⟨F,W,g,r,m⟩ := nest (n:=n) (j:=j) (r:=4) (i:=i) (by unfold i; omega) b
  have hist := ladder_history i (b+(n+1))
  rw [r] at hist
  rw [← ladder_key i] at h
  have gain := Game.real g (by simp [ladder]) (Nat.succ_pos _) m hist h p
  rwa [← r,ladder_key,opow_height] at gain

theorem scale (h : Force (J b) α) (p : 0 < α) (n : ℕ) :
    Force (J (b+(n+1))) (α * stage n) := by
  refine ⟨(finiteForce h p n 0).toValid,?_⟩
  intro B o ρ Q s d earn u bad
  apply le_of_not_gt
  intro low
  have norm := (isNormal_add_right d).comp (isNormal_mul_right p)
  have lim : Order.IsSuccLimit (stage n) := by rw [stage,eqHeight]; exact limitE _
  obtain ⟨a,l,r⟩ := (norm.lt_iff_exists_lt lim).mp low
  obtain ⟨j,w⟩ := finiteCof l
  exact (r.trans (norm.strictMono w)).not_ge ((finiteForce h p n j).add earn u bad)

theorem forceStage (n : ℕ) : Force (J (15+(n+1))) (stage n) := by
  simpa only [one_mul] using scale Game.one one_pos n

theorem forceTop : Force top zeta := by
  refine ⟨⟨⟨0,.initial⟩,(between 14).2.le⟩,?_⟩
  intro B o ρ Q s d earn u bad
  apply le_of_not_gt
  intro low
  have lim : Order.IsSuccLimit zeta := zetaFixed ▸ limitE zeta
  obtain ⟨a,l,r⟩ := ((isNormal_add_right d).lt_iff_exists_lt lim).mp low
  obtain ⟨n,w⟩ := cofinal l
  have q := forceStage n
  exact (r.trans ((isNormal_add_right _).strictMono w)).not_ge (q.add earn u
    (Game.reset bad q.toValid (between _).2 1))

theorem scriptAt (o : OrderD) (h : Q.otp ≤ stage n) : graph.Script o Q := by
  apply Game.scriptAt (forceStage n) _ o
  have principal := isPrincipal_add_omega0_opow (stage n)
  rw [stage,opow_height] at principal
  have l : omega0 < stage n := by rw [stage,eqHeight]; exact large _
  exact ((R5KFairLevels.padding Q).trans (add_le_add_right h _)).trans_eq (principal.add_eq_right l)

theorem script (o : OrderD) (h : Q.otp < zeta) : graph.Script o Q := by
  obtain ⟨n,l⟩ := cofinal h
  exact scriptAt o l.le

#print axioms interval
#print axioms ordinary
#print axioms forceTop
#print axioms script
end R5KVarySeed.Strip
