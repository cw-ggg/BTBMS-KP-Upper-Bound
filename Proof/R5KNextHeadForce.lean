import R5KNextHeadIndex
set_option autoImplicit false
noncomputable section
namespace R5KNextHead
open R5KLowerRestart R5KLowerRestart.Inner Ordinal
open R5KFairOverflow R5KFairOverflow.Deep
open R5KFairLevels (O Force ladder_next)
open R5KLowerGap (J top between)
open R5KLowerPrice.Bridge (ladder ladder_key ladder_history)
variable {b n : ℕ} {x y : O}

noncomputable def amount (n : ℕ) := advance (level 1 n)
noncomputable def bound := advance (theta 2)

theorem ladderFit (b n : ℕ) : ∃ W, ladder (b+(n+1)) = ladder b ++ W ∧
    (strip (whole (line 2 1 n))).fits (b+1) (b+1) W := by
  obtain ⟨W,e,f⟩ := fitLine (k:=2) (j:=1) rfl (b+1) n
  refine ⟨[(b+1,4)]::W,?_,_,_,rfl,⟨[],[],by simp [Low],rfl⟩,f⟩
  rw [show b+(n+1)=b+1+n by omega,e,ladder_next,List.append_assoc]; rfl

theorem scale (h : Force (J b) x) (p : 0 < x) (n : ℕ) :
    Force (J (b+(n+1))) (x * amount n) := by
  obtain ⟨W,e,m⟩ := ladderFit b n
  have g := ladder_history (b+(n+1))
  rw [← ladder_key] at h ⊢
  rw [e] at g ⊢
  have r := (stripGrowth (lineGrowth 2 1 n).rise).rise.real (by simp [ladder]) (Nat.succ_pos b) m g h p
  rwa [advance,fixedE] at r

theorem stage (n : ℕ) : Force (J (15+(n+1))) (amount n) := by
  simpa only [one_mul] using scale R5KFairLevels.one one_pos n

theorem absorb (j : ℕ) : advance (theta (j+1)) = E (theta (j+1)) := by
  have l : omega0 < theta (j+1) := omegaLt.trans_le
    (thetaOne.symm.trans_le (mono.monotone (Nat.succ_pos _)))
  have p := isPrincipal_add_omega0_opow (theta (j+1))
  rw [fix] at p
  rw [advance,p.add_eq_right ((natCast_lt_omega0 2).trans l)]

theorem endpoint : Force (J 17) (E eps) := by
  have h := stage 1
  rwa [amount,first,absorb,thetaOne] at h

theorem oldLt : cap < E eps :=
  (finite 3).symm.trans_lt (normalE.strictMono ((natCast_lt_omega0 _).trans omegaLt))

theorem forceOld : Force (J 17) cap := by
  refine ⟨endpoint.toValid,?_⟩
  intro B o ρ Q s d e i a
  exact ((isNormal_add_right d).strictMono oldLt).le.trans (endpoint.add e i a)

theorem boundEq : bound = E (theta 2) := absorb 1
theorem amountMono : StrictMono amount := normalAdvance.strictMono.comp (levelMono 1)
theorem below (n : ℕ) : amount n < bound := normalAdvance.strictMono (levelLt 1 n)
theorem cofinal (l : y < bound) : ∃ n, y < amount n := by
  obtain ⟨z,a,b⟩ := (normalAdvance.lt_iff_exists_lt (limit 1)).mp l
  obtain ⟨n,q⟩ := cof a
  exact ⟨n+1,b.trans (normalAdvance.strictMono q)⟩

theorem atTop (h : Force (J b) x) (p : 0 < x) : Force top (x * bound) := by
  apply R5KFairLevels.limit ⟨.initial,(between 14).2.le⟩ (fun n => J (b+(n+1)))
    (fun n => x * amount n) (fun _ => (between _).2) (scale h p)
  intro d y l
  have norm := (isNormal_add_right d).comp (isNormal_mul_right p)
  obtain ⟨z,a,w⟩ := (norm.lt_iff_exists_lt (show Order.IsSuccLimit bound from limitE _)).mp l
  obtain ⟨n,q⟩ := cofinal a
  exact ⟨n,w.trans (norm.strictMono q)⟩

theorem forceTop : Force top bound := by simpa only [one_mul] using atTop R5KFairLevels.one one_pos
#print axioms endpoint
#print axioms scale
#print axioms forceTop
end R5KNextHead
