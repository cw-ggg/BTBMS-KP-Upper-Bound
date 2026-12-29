import R5KFairCheckpointMarker
set_option autoImplicit false
noncomputable section
namespace R5KFairCheckpoint
open R5KLowerGap R5KLowerRestart R5KLowerRestart.Inner R5KFairSpan Ordinal
open R5KLowerPrice.Bridge
open R5KFairLevels (O Force ladder_next)
open R5KLowerRestart.FairRun (graph)
open R5KFairCompile (OrderD)
open OmegaY.PTO.Gap

abbrev mass : O := omega0 ^ omega0
noncomputable def stage (n : ℕ) := tower 4 (mass * ((n+1 : ℕ) : O))
noncomputable def upper := tower 4 (mass * omega0)

theorem fitLadder (b n : ℕ) : ∃ W, ladder (b+2*n) = ladder b ++ W ∧ (copies pair n).fits (b+1) W := by
  induction n with
  | zero => exact ⟨[],by simp,rfl⟩
  | succ n ih =>
    obtain ⟨W,e,m⟩ := ih
    have len := congrArg List.length e
    simp [ladder] at len
    rw [show b+2*(n+1) = b+2*n+1+1 by omega,ladder_next,ladder_next,e,List.append_assoc,
      List.append_assoc]
    refine ⟨_,rfl,_,_,rfl,m,?_⟩
    rw [show (b+1)+W.length=b+2*n+1 by omega]; rfl

theorem scale {b : ℕ} {α : O} (h : Force (J b) α) (l : 0 < α) (n : ℕ) :
    Force (J (b+2*(n+1))) (α * stage n) := by
  obtain ⟨W,e,m⟩ := fitLadder b (n+1)
  have g := ladder_history (b+2*(n+1))
  rw [← ladder_key] at h ⊢
  rw [e] at g ⊢
  have p := pairRise.many (n+1)
  have pos : 0 < mass * ((n+1 : ℕ) : O) := mul_pos (opow_pos _ omega0_pos) (by rw [R5KFairCompile.castNext]; exact bot_le.trans_lt (Order.lt_succ _))
  have r := ((p.power pos).power (opow_pos _ omega0_pos)).power (opow_pos _ omega0_pos)
  simpa only [stage,tower,mass] using r.real (c:=(b+1)) (by simp [ladder]) (Nat.succ_pos b) m g h l

theorem forceStage (n : ℕ) : Force (J (15+2*(n+1))) (stage n) := by
  simpa only [one_mul] using scale R5KFairLevels.one one_pos n

theorem endpoint : Force (J 17) bound := by
  have h := forceStage 0
  rw [stage,zero_add,Nat.cast_one,mul_one,mul_one] at h
  exact h

theorem larger : bound < upper := by
  have h := (isNormal_mul_right (show 0 < mass from opow_pos _ omega0_pos)).strictMono one_lt_omega0
  rw [mul_one] at h
  exact (continuous 4).strictMono h

theorem cofinalStage {α : O} (l : α < upper) : ∃ n, α < stage n := by
  have norm := (continuous 4).comp (isNormal_mul_right (show 0 < mass from opow_pos _ omega0_pos))
  obtain ⟨x,a,b⟩ := (norm.lt_iff_exists_lt isSuccLimit_omega0).mp l
  obtain ⟨n,rfl⟩ := lt_omega0.mp a
  exact ⟨n,b.trans (norm.strictMono (Nat.cast_lt.mpr (Nat.lt_succ_self n)))⟩

theorem full {Q : Declared.Order} (h : Q.otp < upper) : Q.full.otp < upper := by
  have a : omega0 < omega0 ^ omega0 := by
    simpa using (isNormal_opow one_lt_omega0).strictMono one_lt_omega0
  have l := ((a.trans R5KFairLevels.higher).trans higher).trans larger
  exact (R5KFairLevels.padding Q).trans_lt (isPrincipal_add_omega0_opow (tower 3 (mass*omega0)) l h)

theorem script {Q : Declared.Order} (o : OrderD) (h : Q.otp < upper) : graph.Script o Q := by
  obtain ⟨n,l⟩ := cofinalStage (full h)
  exact R5KFairLevels.scriptAt (forceStage n) l.le o

#print axioms endpoint
#print axioms script
end R5KFairCheckpoint
