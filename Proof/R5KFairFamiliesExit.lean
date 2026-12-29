import R5KFairFamiliesTrace

/-! Exclusion of all three non-source origins. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairFamilies
open R5KFairCompile R5KLogic R5KLowerGap Function
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OneY.PairPTO.ACA.Second R4Logic

variable {w : World} {o : OrderD} {ρ : Valuation} {k i L : ℕ} {Q : Declared.Order}
  {F : Set Formula} {A : N Obj}

theorem seed_ready (w : World) : Ready w (seed (atom 0) (atom 1)) := by
  intro j; by_cases e : j = 1 <;> simp [seed,e,Avail,atom]

theorem trace_good : ¬Trace body o ρ L k w (tr (seed (atom 0) (atom 1)) true Small.good.form) := by
  apply plain (seed_ready w) Small.good.mat
  simpa [Sat,Small.spec,seed] using good

theorem trace_test {u : Obj} (a : Avail w u) : ¬Trace body o ρ L k w
    (tr (update (seed (atom 0) (atom 1)) 2 u) false Small.surjection.form) := by
  have r : Ready w (update (seed (atom 0) (atom 1)) 2 u) := by
    intro j; by_cases e : j = 2
    · simpa [e] using a
    rw [update_of_ne e]; exact seed_ready w _
  apply plain r (Matrix.neg Small.surjection.mat)
  simpa [Sat,Formula.Real,Small.spec,seed] using no_test u

theorem initial_ready {u : Obj} (a : Avail w u) : Ready w (extend initial u) :=
  extend_ready (fun _ _ m => by cases m) a

theorem trace_root {P : N (Option Bool)} {u : Obj} (e : goal Q = .quant true P)
    (s : P.SmallN) (a : Avail w u) :
    ¬Trace body o ρ L k w (P.dual.map (extend initial u)) := by
  apply exclude (initial_ready a) s.dual
  rw [N.holds_dual]
  obtain ⟨P',e',_,h⟩ := goal_witness rel Q initial
  rw [e] at e'; cases e'
  exact fun p => no_root Q u (congrFun h u ▸ p)

theorem from_origin (org : Origin Q F w A) (t : Trace body o ρ L k w A) :
    ∃ p ∈ F, Source.Base p ∧ ∃ τ, Ready w τ ∧ A = tr τ true p := by
  cases org with
  | source p j s τ a => exact ⟨p,j,s,τ,a,rfl⟩
  | good => exact (trace_good t).elim
  | test _ a => exact (trace_test a t).elim
  | root _ _ e m a => exact (trace_root e m a t).elim

theorem track_source {p : Formula} {τ : ℕ → Obj} (z : Core body o ρ Q i L w)
    (pay : Pay w (bank L k)) (d : size p ≤ L) (b : size p < k) (a : Ready w τ)
    (h : No body o ρ w (tr τ true p)) : Trace body o ρ L k w (tr τ true p) := by
  have e : (tr id true p).map τ = tr τ true p := by rw [tr_map,comp_id]
  rw [← e] at h ⊢
  exact track _ z.lose pay d b a h

theorem good_closed (z : Core body o ρ Q i L w) (pay : Pay w (bank L k))
    (d : size Small.good.form ≤ L) (b : size Small.good.form < k) :
    ¬No body o ρ w (tr (seed (atom 0) (atom 1)) true Small.good.form) :=
  fun h => trace_good (track_source z pay d b (seed_ready w) h)

theorem test_closed {u : Obj} (a : Avail w u) (z : Core body o ρ Q i L w)
    (pay : Pay w (bank L k)) (d : size Small.surjection.form ≤ L) (b : size Small.surjection.form < k) :
    ¬Yes body o ρ w (tr (update (seed (atom 0) (atom 1)) 2 u) true Small.surjection.form) := by
  intro h
  apply trace_test (o := o) (ρ := ρ) (L := L) (k := k) a
  change Trace _ _ _ _ _ _ (tr _ true (.neg Small.surjection.form))
  apply track_source z pay
  · simpa only [size,tr,← tr_dual _ true,N.depth_dual] using d
  · simpa only [size,tr,← tr_dual _ true,N.depth_dual] using b
  · intro j; by_cases e : j = 2
    · simpa [e] using a
    rw [update_of_ne e]; exact seed_ready w _
  rwa [No,tr_dual,tr]

theorem root_closed (z : Core body o ρ Q i L w) (pay : Pay w (bank L k))
    (d : (goal Q).depth ≤ L+1) (b : (goal Q).depth ≤ k) : ¬readout body o ρ Q w := by
  rintro ⟨P,u,e,m,a,h,_⟩
  rw [e,N.depth] at d b
  apply trace_root (o := o) (ρ := ρ) (L := L) (k := k) e m a
  apply track _ z.lose pay (by rw [N.depth_dual]; omega) (by rw [N.depth_dual]; omega) (initial_ready a)
  rwa [No,N.map_dual,N.dual_dual]

end R5KFairFamilies
