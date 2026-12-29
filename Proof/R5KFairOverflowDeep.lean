import R5KFairOverflowTheta
set_option autoImplicit false
noncomputable section
namespace R5KFairOverflow.Deep
open R5KLowerRestart R5KLowerRestart.Inner Ordinal
open R5KLowerGap (J top between)
open R5KLowerPrice.Bridge (ladder ladder_key ladder_history)
open R5KFairLevels (O Force ladder_next)
variable {b k j : ℕ} {α β : O}

noncomputable def line (k j : ℕ) : ℕ → Forest k
  | 0 => empty
  | n+1 => node j (line k j n)

theorem lineGrowth (k j n : ℕ) : Growth (line k j n) (level j n) := by
  induction n with
  | zero => exact .zero
  | succ n ih => rw [nextLevel]; exact grow j ih

theorem fitLine (h : k+1+j = 4) (b n : ℕ) :
    ∃ W, ladder (b+n) = ladder b ++ W ∧ (line k j n).fits (b+1) (b+1) W := by
  induction n generalizing b with
  | zero => exact ⟨[],by simp,rfl⟩
  | succ n ih =>
    obtain ⟨W,e,m⟩ := ih (b+1)
    refine ⟨[(b+1,4)]::W,?_,_,_,rfl,⟨[],[],by simp [Low],by rw [h]; rfl⟩,m⟩
    rw [show b+(n+1)=b+1+n by omega,e,ladder_next,List.append_assoc]; rfl

theorem scaleLine (h : Force (J b) α) (p : 0 < α) (eq : k+1+j = 4) (n : ℕ) :
    Force (J (b+n)) (α * omega0 ^ level j n) := by
  obtain ⟨W,e,m⟩ := fitLine eq b n
  have g := ladder_history (b+n)
  rw [← ladder_key] at h ⊢
  rw [e] at g ⊢
  exact (lineGrowth k j n).rise.real (by simp [ladder]) (Nat.succ_pos b) m g h p

noncomputable def cap := theta 4
noncomputable def credit (n : ℕ) : O := omega0 ^ level 3 (n+1)

theorem scale (h : Force (J b) α) (p : 0 < α) (n : ℕ) :
    Force (J (b+(n+1))) (α * credit n) := scaleLine h p (k:=0) (j:=3) rfl _

theorem forceStage (n : ℕ) : Force (J (15+(n+1))) (credit n) := by
  simpa only [one_mul] using scale R5KFairLevels.one one_pos n

theorem forceEpsTwo : Force (J 16) (theta 3) := by
  have h := forceStage 0
  rwa [credit,zero_add,first,fix 2] at h

theorem creditLt (n : ℕ) : credit n < cap :=
  ((isNormal_opow one_lt_omega0).strictMono (levelLt 3 (n+1))).trans_eq (fix 3)

theorem cofinal (l : β < cap) : ∃ n, β < credit n := by
  obtain ⟨n,t⟩ := cof (j:=3) l
  exact ⟨n,t.trans_le ((isNormal_opow one_lt_omega0).strictMono.id_le _)⟩

theorem atTop (h : Force (J b) α) (p : 0 < α) : Force top (α * cap) := by
  apply R5KFairLevels.limit ⟨.initial,(between 14).2.le⟩ (fun n => J (b+(n+1)))
    (fun n => α * credit n) (fun _ => (between _).2) (scale h p)
  intro d x l
  have norm := (isNormal_add_right d).comp (isNormal_mul_right p)
  obtain ⟨z,a,w⟩ := (norm.lt_iff_exists_lt (limit 3)).mp l
  obtain ⟨n,q⟩ := cofinal a
  exact ⟨n,w.trans (norm.strictMono q)⟩

theorem forceTop : Force top cap := by simpa only [one_mul] using atTop R5KFairLevels.one one_pos

#print axioms forceEpsTwo
#print axioms forceTop
end R5KFairOverflow.Deep
