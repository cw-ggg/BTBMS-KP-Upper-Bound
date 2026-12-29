import R5KFairInductionChain

/-! Finite height guards with arbitrary first-order consequents. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairInduction
open R5KFairCompile hiding member
open Function R5KLogic R5KLowerGap R5KFairAxioms
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KLowerRestart.FairRun (X graph)
variable {w v : World} {o : OrderD} {ρ : Valuation} {k L i : ℕ} {τ : ℕ → Obj}
  {Q : Declared.Order} {F : Set Formula} {q : Formula} {x : Obj}

variable {g p : Formula} {n : ℕ}

/-- A bound in the external membership relation is required only on the
bounded guard. There is no semantic interpretation of p here. -/
inductive Path (τ : ℕ → Obj) (g : Formula) : ℕ → Obj → Prop where
  | point {y : Obj} : Sat (update τ 0 y) g → Path τ g 0 y
  | child {r : ℕ} {y z : Obj} : Path τ g r y → member z y → Sat (update τ 0 z) g → Path τ g (r+1) z

def FiniteHeight (g : Formula) := ∃ n, ∀ τ x, ¬Path τ g n x

theorem guard_at (m : Matrix true g) (a : Ready w τ) (u : Avail w x)
    (t : Trace body o ρ L k w (tr (update τ 0 x) true (g.imp p))) : Sat (update τ 0 x) g := by
  by_contra h
  cases k with
  | zero => simp [Trace] at t
  | succ k =>
    rw [Formula.imp,tr,tr,Bool.not_true,Trace] at t
    obtain ⟨_,_,j,s⟩ := t _ (.inl rfl)
    rw [tr_map] at s
    have b := ready_update a 0 u
    exact plain (shift_ready b j.toKeep) (.neg m) (moved b j.toKeep (.neg m) h) s

theorem path_of_spine (m : Matrix true g) (a : Ready w τ) (z : Core body o ρ Q i L w)
    (pay : Pay w (bank L (L+1))) (d : size (g.imp p) ≤ L) (s : Spine o ρ w τ (g.imp p) n x) :
    Path τ g n x := by
  have node {y : Obj} (u : Avail w y) (h : Counter o ρ w τ (g.imp p) y) : Sat (update τ 0 y) g :=
    guard_at m a u (track_source z pay d (Nat.lt_succ_of_le d) (ready_update a 0 u) h)
  induction s with
  | start u h => exact .point (node u h)
  | more b e h ih => exact .child ih e (node (R5KFairAxioms.down b.last.1 e) h)

/-- Alternating slots 0 and 2 give all finite rank tests without slot 1. -/
noncomputable def rankTest : ℕ → ℕ → ℕ → Formula
  | 0,i,_ => .neg (.eq i i)
  | n+1,i,j => every j i (rankTest n j i)

theorem rank_mat (n i j : ℕ) (h : i ≠ j) : Matrix true (rankTest n i j) := by
  induction n generalizing i j with
  | zero => exact .neg (.eq _ _)
  | succ n ih => exact every_small h.symm (ih _ _ h.symm)

theorem rank_fresh (n i j : ℕ) (h : i ≠ 1) (k : j ≠ 1) : ¬(rankTest n i j).free false 1 := by
  induction n generalizing i j with
  | zero => simp [rankTest,Formula.free,Ne.symm h]
  | succ n ih => simp [rankTest,every,bounded,Formula.free,bel,Ne.symm h,Ne.symm k,ih j i k h]

noncomputable def Below : ℕ → Obj → Prop
  | 0,_ => False
  | n+1,x => ∀ y, member y x → Below n y

theorem rank_real (n i j : ℕ) (h : i ≠ j) (σ : ℕ → Obj) :
    Sat σ (rankTest n i j) ↔ Below n (σ i) := by
  induction n generalizing i j σ with
  | zero => simp [Sat,rankTest,Formula.Real,Below]
  | succ n ih =>
    rw [Sat,rankTest,every_real h.symm,Below]
    exact forall_congr' fun y => imp_congr_right fun _ => by
      simpa only [update_self] using ih j i h.symm (update σ j y)

theorem rank_finite (n : ℕ) : FiniteHeight (rankTest n 0 2) := by
  refine ⟨n,fun τ x s => ?_⟩
  have aux {r m : ℕ} {y : Obj} (u : Path τ (rankTest n 0 2) r y) (e : r+m = n) :
      Below m y := by
    induction u generalizing m with
    | point h =>
      have t := (rank_real _ _ _ (by decide : (0 : ℕ) ≠ 2) _).mp h
      rw [update_self] at t
      rw [zero_add,eq_comm] at e; exact e ▸ t
    | child _ l _ ih =>
      exact ih (m := m+1) (by omega) _ l
  exact aux s (m := 0) rfl

end R5KFairInduction
