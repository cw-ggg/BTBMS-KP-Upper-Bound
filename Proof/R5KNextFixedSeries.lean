import R5KNextFixedPath
set_option autoImplicit false
noncomputable section
namespace R5KNextFixed
open R5KVarySeed Ordinal
open R5KFairLevels (O)
open Strip (E normalE limitE)

/-- ε 枚举的不动点枚举。 -/
def Z : O → O := deriv E

theorem fixedZ (x : O) : E (Z x) = Z x := deriv_fp normalE x
theorem normalZ : Order.IsNormal Z := isNormal_deriv _
theorem limitZ (x : O) : Order.IsSuccLimit (Z x) := fixedZ x ▸ limitE (Z x)
theorem zeta : Z 0 = Strip.zeta := deriv_zero_right _
theorem fixed (x : O) : omega0 ^ Z x = Z x := by
  exact (congrArg (fun y : O => omega0 ^ y) (fixedZ x).symm).trans ((Strip.fixedE _).trans (fixedZ x))

def varying (k d : ℕ) : Index (k+1) where
  val i := i+d+1-(k+2)
  stable := by
    refine ⟨k+2,?_⟩
    intro i j l s
    unfold liftAt; split <;> omega

theorem high (k d : ℕ) : ∃ m, ∀ i ≥ m, k+1+((varying k d).val i+1) = i+d+1 := by
  exact ⟨k+2,fun _ _ => by unfold varying; simp only; omega⟩

variable {k d n : ℕ} {x : O}

theorem initialPath (k n : ℕ) : ∃ F : Family k, Flex F (E^[n] 0) ∧ FitsPath F (fun _ => k+2*n) n := by
  induction n generalizing k with
  | zero => exact ⟨nil k,.zero,0,fun _ _ _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨F,p,m⟩ := ih (k+2)
    rw [Function.iterate_succ_apply',show k+2*(n+1)=k+2+2*n by omega]
    exact ⟨_,enumerate (const _ (2*n)) p,wrap _ m ⟨0,fun _ _ => by simp only [const]; omega⟩⟩

theorem first (k : ℕ) : Flex (peak k 0) (Z 0) := by
  apply Flex.lim (limitZ _) (fun n => E^[n+1] 0)
  · intro x l
    rw [zeta,Strip.zeta] at l
    obtain ⟨n,b⟩ := lt_nfp_iff.mp l
    refine ⟨n,?_⟩
    rw [Function.iterate_succ_apply']
    exact b.trans_le (normalE.strictMono.id_le _)
  intro n
  obtain ⟨F,p,m⟩ := initialPath k (n+1)
  exact .via (movePath m (by omega) ⟨k+2*(n+1),fun _ _ => by omega⟩) p

theorem nextPath (h : ∀ k, Flex (peak k d) x) (k n : ℕ) :
    ∃ F : Family k, Flex F (E^[n] (Order.succ x)) ∧ FitsPath F (fun i => i+d+1) (2+n) := by
  induction n generalizing k with
  | zero => exact ⟨_,next (h k),pairFits k d⟩
  | succ n ih =>
    obtain ⟨F,p,m⟩ := ih (k+2)
    rw [Function.iterate_succ_apply']
    exact ⟨_,enumerate (varying k d) p,wrap _ m (high k d)⟩

/-- 高一个相对字母，得到下一个 ε 枚举不动点。 -/
theorem successor (h : ∀ k, Flex (peak k d) (Z x)) (k : ℕ) :
    Flex (peak k (d+1)) (Z (Order.succ x)) := by
  apply Flex.lim (limitZ _) (fun n => E^[n] (Order.succ (Z x)))
  · intro y l
    rw [Z,deriv_succ] at l
    exact lt_nfp_iff.mp l
  intro n
  obtain ⟨F,p,m⟩ := nextPath h k n
  exact .via (movePath m (by omega) ⟨0,fun _ _ => by omega⟩) p

theorem series (d k : ℕ) : Flex (peak k d) (Z d) := by
  induction d generalizing k with
  | zero => rw [Nat.cast_zero]; exact first k
  | succ d ih => rw [R5KFairCompile.castNext]; exact successor ih k

#print axioms series
end R5KNextFixed
