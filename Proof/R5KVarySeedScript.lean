import R5KVarySeedForce
set_option autoImplicit false
noncomputable section
namespace R5KVarySeed.Game
open R5KLowerRestart R5KLowerRestart.Inner R5KLowerGap BTBMS Ordinal OmegaY.PTO.Gap
open R5KFairCompile (OrderD)
open R5KLowerRestart.FairRun (graph)
open R5KFairOverflow.Deep (clear level theta first fix)
variable {U W : Word} {i k j n t : ℕ} {α β : O} {p q : Key} {F : R5KFairOverflow.Forest k}

theorem transport (h : Force p α) (v : Valid q) (l : p ≤ q) : Force q α := by
  rcases l.lt_or_eq with lt|rfl
  · exact ⟨v,fun e i b => h.add e i (reset b h.toValid lt 1)⟩
  exact h

theorem keep (len : 0 < U.length) (h : Force (Inner.print i U) α)
    (g : History i (U ++ W)) : Force (Inner.print i (U ++ W)) α := by
  have l := prefix_le i len W
  have b := h.floor.trans l
  exact transport h ⟨⟨i,.history g (scopeKey _ _)
    ((show relKey 0 (price 0 4) ≤ J 14 by decide +kernel).trans b)⟩,b⟩ l

theorem real (r : Growth F β) (len : U.length = t+1) (pt : 0 < t)
    (fit : F.fits t t W) (g : History i (U ++ W))
    (h : Force (Inner.print i U) α) (pos : 0 < α) :
    Force (Inner.print i (U ++ W)) (α * omega0 ^ β) := by
  induction r generalizing W with
  | zero => simpa using keep (by omega) h g
  | up s _ ih =>
    obtain ⟨V,R,v,_,a,b⟩ := s len pt le_rfl (clear len) fit g
    have m : 2 ≤ (U ++ V).length := by simp; omega
    rw [opow_succ,← mul_assoc]
    exact (ih v (.drop a m)).raise (mul_pos pos (opow_pos _ omega0_pos)) (keep (by omega) h g).toValid
      ((extend i (by omega) R []).trans_le b)
  | via s _ ih =>
    obtain ⟨V,v,a,b⟩ := s len pt le_rfl (clear len) fit g
    exact transport (ih v a) (keep (by omega) h g).toValid b
  | @lim _ _ l f cof _ ih =>
    refine ⟨(keep (by omega) h g).toValid,?_⟩
    intro B o ρ Q s d earn u bad
    apply le_of_not_gt
    intro low
    have norm := ((isNormal_add_right d).comp (isNormal_mul_right pos)).comp
      (isNormal_opow one_lt_omega0)
    obtain ⟨a,v,b⟩ := (norm.lt_iff_exists_lt l).mp low
    obtain ⟨n,w⟩ := cof a v
    exact (b.trans (norm.strictMono w)).not_ge ((ih n fit g).add earn u bad)

theorem scaleLine (h : Force (J t) α) (p : 0 < α) (eq : k+1+j = i+4) (n : ℕ) :
    Force (J (t+n)) (α * omega0 ^ level j n) := by
  obtain ⟨W,e,m⟩ := fitLine eq t n
  have g := ladder_history i (t+n)
  rw [← ladder_key i] at h ⊢
  rw [e] at g ⊢
  exact real (lineGrowth k j n) (by simp [ladder]) (Nat.succ_pos t) m g h p

theorem scaleFinite (h : Force (J t) α) (p : 0 < α) (j : ℕ) :
    Force (J (t+1)) (α * theta (j+1)) := by
  have c := scaleLine h p (i:=j) (k:=2) (j:=j+1) (by omega) 1
  rwa [first,fix] at c

theorem scale (h : Force (J t) α) (p : 0 < α) : Force (J (t+1)) (α * epsOmega) := by
  refine ⟨(scaleFinite h p 0).toValid,?_⟩
  intro B o ρ Q s d earn u bad
  apply le_of_not_gt
  intro low
  have norm := (isNormal_add_right d).comp (isNormal_mul_right p)
  obtain ⟨a,l,b⟩ := (norm.lt_iff_exists_lt limit).mp low
  obtain ⟨j,w⟩ := Ordinal.lt_iSup_iff.mp l
  exact (b.trans (norm.strictMono w)).not_ge ((scaleFinite h p j).add earn u bad)

theorem force16 : Force (J 16) epsOmega := by simpa only [one_mul] using scale one one_pos

theorem stages (n : ℕ) : Force (J (15+n)) (epsOmega ^ (n : O)) := by
  induction n with
  | zero => simpa using one
  | succ n ih =>
    rw [R5KFairCompile.castNext,opow_succ]
    exact scale ih (opow_pos _ (one_pos.trans large))

theorem cofinal (l : β < cap) : ∃ n : ℕ, β < epsOmega ^ (n : O) := by
  obtain ⟨a,m,b⟩ := ((isNormal_opow large).lt_iff_exists_lt isSuccLimit_omega0).mp l
  obtain ⟨n,rfl⟩ := lt_omega0.mp m
  exact ⟨n,b⟩

theorem omegaSmall : omega0 < epsOmega := by
  exact R5KFairOverflow.omegaLt.trans (R5KFairOverflow.Deep.thetaOne.symm.trans_lt (below 0))

theorem script {Q : Declared.Order} (o : OrderD) (l : Q.otp < cap) : graph.Script o Q := by
  obtain ⟨n,u⟩ := cofinal l
  have k := (isNormal_opow large).strictMono (Nat.cast_lt.mpr (Nat.lt_succ_self n))
  have h : omega0 + epsOmega ^ (n : O) ≤ epsOmega ^ ((n+1 : ℕ) : O) := by
    have t := (isNormal_opow large).strictMono.monotone
      (show (1 : O) ≤ ((n+1 : ℕ) : O) by exact_mod_cast Nat.succ_pos n)
    rw [opow_one] at t
    have b : epsOmega ^ ((n+1 : ℕ) : O) = omega0 ^ (epsOmega * ((n+1 : ℕ) : O)) := by
      rw [opow_mul,fixed]
    exact (isPrincipal_add_omega0_opow _ ((omegaSmall.trans_le t).trans_eq b)
      (k.trans_eq b)).le.trans_eq b.symm
  exact scriptAt (stages (n+1)) ((R5KFairLevels.padding Q).trans
    ((add_le_add_right u.le omega0).trans h)) o

#print axioms force16
#print axioms script
end R5KVarySeed.Game
