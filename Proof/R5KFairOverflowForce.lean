import R5KFairOverflowCopy
set_option autoImplicit false
noncomputable section
namespace R5KFairOverflow
open R5KLowerRestart R5KLowerRestart.Inner Ordinal BTBMS
open R5KLowerGap (J)
open R5KLowerPrice.Bridge (ladder ladder_key ladder_history)
open R5KFairSpan (tower)
open R5KFairCheckpoint (Rise Pattern down pair pairRise mass upper atom join blockRise copyStep)
open R5KFairLevels (O Force ladder_next)

variable {α β : O} {b n : ℕ}

theorem real {P : Pattern 3} {W : Word} (h : Force (J b) α) (l : 0 < α)
    (e : ladder n = ladder b ++ W) (p : P.fits (b+1) W) (r : Rise 3 P β) (pos : 0 < β) :
    Force (J n) (α * tower 4 β) := by
  have g := ladder_history n
  rw [← ladder_key] at h ⊢
  rw [e] at g ⊢
  have a := ((r.power pos).power (opow_pos _ omega0_pos)).power (opow_pos _ omega0_pos)
  exact a.real (by simp [ladder]) (Nat.succ_pos b) p g h l

def double : Pattern 4 where
  fits := pair.fits
  high := by rintro c _ rfl i m; simp [R5KFairSpan.trace,R5KFairSpan.head] at m; omega
  move := pair.move

theorem extend4 {P : Pattern 4} (r : Rise 3 (down P) β) (pos : 0 < β) :
    Rise 3 (down (join P (atom 4))) (β * omega0) := by
  have s : R5KFairCheckpoint.Next (join P (atom 4)) P := by
    rintro U W c len cap ⟨V,T,rfl,v,R,rfl,m⟩ g
    rw [← List.append_assoc] at g ⊢
    exact ⟨_,_,v,m,g,le_rfl⟩
  exact blockRise (by simpa using (Rise.zero (P:=atom 3)).add r) pos (copyStep s)

theorem scaleUpper (h : Force (J b) α) (l : 0 < α) : Force (J (b+3)) (α * upper) := by
  have a : 0 < mass := opow_pos _ omega0_pos
  have s := extend4 (P:=double) pairRise a
  refine real (W:=[[(b+1,4)],[(b+2,4)],[(b+3,4)]]) h l ?_ ?_ s (mul_pos a omega0_pos)
  · rw [ladder_next,ladder_next,ladder_next,List.append_assoc,List.append_assoc]; rfl
  exact ⟨[[(b+1,4)],[(b+2,4)]],[[(b+3,4)]],rfl,rfl,_,rfl,le_rfl⟩

theorem endpoint : Force (J 18) upper := by
  simpa only [one_mul] using scaleUpper R5KFairLevels.one one_pos

noncomputable def chain (k : ℕ) : ℕ → Forest k
  | 0 => empty
  | n+1 => tree (chain k n)

theorem chainHeight (k n : ℕ) : Height (chain k n) (tower n 0) := by
  induction n with
  | zero => exact .zero
  | succ n ih => exact ih.power

theorem fit (b n : ℕ) : ∃ W, ladder (b+n) = ladder b ++ W ∧ (chain 3 n).fits (b+1) (b+1) W := by
  induction n generalizing b with
  | zero => exact ⟨[],by simp,rfl⟩
  | succ n ih =>
    obtain ⟨W,e,m⟩ := ih (b+1)
    refine ⟨[(b+1,4)]::W,?_,_,_,rfl,⟨[],[],by simp [Low],rfl⟩,m⟩
    rw [show b+(n+1)=b+1+n by omega,e,ladder_next,List.append_assoc]; rfl

noncomputable def stage (n : ℕ) : O := tower 4 (tower (n+1) 0)

theorem scale (h : Force (J b) α) (l : 0 < α) (n : ℕ) :
    Force (J (b+(n+1))) (α * stage n) := by
  obtain ⟨W,e,m⟩ := fit b (n+1)
  exact real (P:=pattern (chain 3 (n+1))) h l e ⟨_,le_rfl,m⟩ (chainHeight 3 (n+1)).rise (opow_pos _ omega0_pos)

theorem forceStage (n : ℕ) : Force (J (15+(n+1))) (stage n) := by
  simpa only [one_mul] using scale R5KFairLevels.one one_pos n
#print axioms endpoint
#print axioms forceStage
end R5KFairOverflow
