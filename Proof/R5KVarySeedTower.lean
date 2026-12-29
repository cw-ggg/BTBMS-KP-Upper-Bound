import R5KVarySeedIndex
set_option autoImplicit false
noncomputable section
namespace R5KVarySeed.Strip
open R5KLowerRestart R5KLowerRestart.Inner R5KLowerGap Ordinal
open R5KFairOverflow (Forest empty Low)
open R5KFairLevels (O)
variable {r i j b n : ℕ} {x y : O}

noncomputable def height (n : ℕ) (x : O) := E^[n+1] x
noncomputable def stage (n : ℕ) := height n omega0
noncomputable def zeta : O := nfp E 0

theorem eqHeight (n : ℕ) (x : O) : height n x = E (E^[n] x) := Function.iterate_succ_apply' ..

theorem normalH (n : ℕ) : Order.IsNormal (height n) := by
  induction n with
  | zero => exact normalE
  | succ n ih =>
    rw [show height (n+1) = E ∘ height n by funext x; rw [eqHeight]; rfl]
    exact normalE.comp ih

theorem opow_height (n : ℕ) (x : O) : omega0 ^ height n x = height n x := by
  rw [eqHeight,fixedE]

theorem absorb (j n : ℕ) (x : O) : advance j (height n x) = height (n+1) x := by
  have principal := isPrincipal_add_omega0_opow (height n x)
  rw [opow_height] at principal
  have l : omega0 < height n x := by rw [eqHeight]; exact large _
  rw [advance,principal.add_eq_right ((natCast_lt_omega0 j).trans l),eqHeight (n+1)]; rfl

/-- The innermost index is j. Every outer strip spends two more letters. -/
theorem nest (eq : r+2*(n+1)+j = i+4) (b : ℕ) :
    ∃ (F : Forest r) (W : Word), Growth F (height n j) ∧
      ladder i (b+(n+1)) = ladder i b ++ W ∧ F.fits (b+1) (b+1) W := by
  induction n generalizing r b with
  | zero =>
    refine ⟨strip j empty,[[(b+1,i+4)]],?_,ladder_next _ _,_,_,rfl,
      ⟨[],[],by simp [Low],by rw [show r+1+(j+1)=i+4 by omega]; rfl⟩,rfl⟩
    have g := stripGrowth j (Growth.zero (P:=(empty : Forest (r+2))))
    rw [advance,add_zero] at g; exact g
  | succ n ih =>
    obtain ⟨F,W,g,e,m⟩ := ih (r:=r+2) (by omega) (b+1)
    let a := 2*(n+1)+j
    have q : r+1+(a+1) = i+4 := by unfold a; omega
    refine ⟨strip a F,[(b+1,i+4)]::W,by rw [← absorb a]; exact stripGrowth a g,
      ?_,_,_,rfl,⟨[],[],by simp [Low],by rw [q]; rfl⟩,m⟩
    rw [show b+(n+1+1)=b+1+(n+1) by omega,e,ladder_next,List.append_assoc]; rfl

theorem finiteCof (h : x < stage n) : ∃ j : ℕ, x < height n j := by
  obtain ⟨a,l,b⟩ := ((normalH n).lt_iff_exists_lt isSuccLimit_omega0).mp h
  obtain ⟨j,rfl⟩ := lt_omega0.mp l
  exact ⟨j,b⟩

theorem zetaFixed : E zeta = zeta := nfp_fp normalE 0

theorem zetaLeast (h : E x ≤ x) : zeta ≤ x := nfp_le_fp normalE.strictMono.monotone bot_le h

theorem omegaZeta : omega0 < zeta := (large zeta).trans_eq zetaFixed

theorem stageLt (n : ℕ) : stage n < zeta := by
  induction n with
  | zero => exact (normalE.strictMono omegaZeta).trans_eq zetaFixed
  | succ n ih =>
    rw [stage,eqHeight]
    exact (normalE.strictMono ih).trans_eq zetaFixed

theorem cofinal (l : x < zeta) : ∃ n, x < stage n := by
  obtain ⟨n,h⟩ := lt_nfp_iff.mp l
  have low : E^[n] 0 ≤ E^[n+1] omega0 := by
    rw [Function.iterate_succ_apply]
    exact normalE.strictMono.monotone.iterate n bot_le
  exact ⟨n,h.trans_le low⟩

theorem surpass : E (R5KFairOverflow.Deep.theta 2) < stage 1 := by
  rw [stage,eqHeight]
  exact normalE.strictMono ((finite 1).symm.trans_lt (normalE.strictMono (natCast_lt_omega0 _)))

#print axioms nest
#print axioms zetaFixed
#print axioms surpass
end R5KVarySeed.Strip
