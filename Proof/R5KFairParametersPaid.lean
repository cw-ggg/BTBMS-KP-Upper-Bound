import R5KFairParametersPaths

/-! Exclusion of all three non-source origins. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairParameters
open R5KFairFamilies (Ready initial_ready seed_ready shift_ready single single_mat single_fresh withOmega)
open R5KFairCompile R5KLogic R5KLowerGap Function
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OneY.PairPTO.ACA.Second R4Logic

variable {w : World} {o : OrderD} {ρ : Valuation} {k i L : ℕ} {Q : Declared.Order}
  {F : Set Formula} {A : N Obj}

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

theorem trace_root {P : N (Option Bool)} {u : Obj} (e : goal Q = .quant true P)
    (s : P.SmallN) (a : Avail w u) :
    ¬Trace body o ρ L k w (P.dual.map (extend initial u)) := by
  apply exclude (initial_ready a) s.dual
  rw [N.holds_dual]
  obtain ⟨P',e',_,h⟩ := goal_witness rel Q initial
  rw [e] at e'; cases e'
  exact fun p => no_root Q u (congrFun h u ▸ p)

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


open GapStudy.Separation OneY.PairPTO OneY.PairPTO.ACA
variable {τ : ℕ → Obj} {p : Formula}

def Safe (p : Formula) := Source.Base p ∧ ∀ {w o ρ L k τ}, Ready w τ →
  ¬Trace body o ρ L k w (tr τ true p)

theorem safe_ext : Safe Small.extension.form := ⟨.ext,fun a => trace_ext a⟩
theorem safe_pair : Safe (.ex 2 Small.pairing.form) := ⟨.pair,fun a => trace_pair a⟩
theorem safe_union : Safe (.ex 1 Small.union.form) := ⟨.union,fun a => trace_union a⟩
theorem safe_sep (m : Matrix true p) (h : ¬p.free false 2) : Safe (.ex 2 (Source.sep p)) :=
  ⟨.separate m h,fun a => trace_sep a m h⟩

theorem safe_collect (m : Matrix true p) (h : ¬p.free false 3) (c : Covered p ∨ Capped p) :
    Safe (Schema.collect p) := ⟨.collect m h,fun a => trace_collect a m h c⟩

theorem safe_single : Safe (Schema.collect single) := safe_collect single_mat single_fresh (.inl cover_single)
theorem cap_eq {i : ℕ} (n : i ≠ 0) (d : i ≠ 1) : Capped (.eq 1 i) := by
  intro w σ a
  obtain ⟨z,r,h⟩ := pairing (a i) (a i)
  refine ⟨z,r,fun _ _ => ⟨_,(h _).mpr (.inl rfl),?_⟩⟩
  simp [Formula.Real,n,d]

theorem cap_member : Capped (bel 0 1) := by
  intro w σ a
  obtain ⟨z,r,h⟩ := pairing (a 2) (a 2)
  refine ⟨z,r,fun x m => ⟨_,(h _).mpr (.inl rfl),?_⟩⟩
  simp [bel,Formula.Real]; exact m

theorem safe_duo {t : ℕ} (u : t ≠ 0) (v : t ≠ 1) (l : t ≠ 3) (r : t ≠ 4) :
    Safe (Schema.collect (duo 0 1 t)) := safe_collect (duo_mat (by decide))
      (duo_free (by decide) (by decide) l) (.inl (cover_duo u v r))

theorem safe_omega : Safe (Schema.collect withOmega) :=
  safe_duo (t := 2) (by decide) (by decide) (by decide) (by decide)

theorem safe_word (l : List ℕ) : Safe (Schema.collect (nested l 1 5)) := by
  obtain ⟨m,h⟩ := nested_small l (show Reg 1 5 by unfold Reg; omega)
  exact safe_collect m h (.inl (cover_word l))

theorem safe_restricted (l : List ℕ) (m : Matrix true p) (f : ¬p.free false 3) :
    Safe (Schema.collect ((nested l 1 5).and p)) := by
  obtain ⟨a,h⟩ := nested_small l (show Reg 1 5 by unfold Reg; omega)
  exact safe_collect (.both a m) (by simp [Formula.free,h,f]) (.inl (Covered.and (cover_word l) p))

theorem Safe.closed (s : Safe p) (l : Lose o ρ w) (pay : Pay w (bank L k))
    (d : size p ≤ L) (b : size p < k) (a : Ready w τ) : ¬No body o ρ w (tr τ true p) := by
  intro h
  apply s.2 (o := o) (ρ := ρ) (L := L) (k := k) a
  have e : (tr id true p).map τ = tr τ true p := by rw [tr_map,comp_id]
  rw [← e] at h ⊢
  exact track _ l pay d b a h

theorem Safe.paid (s : Safe p) (z : Core body o ρ Q i L w) (pay : Pay w (bank L (k+1)))
    (d : size p ≤ L) (b : size p < k) (a : Ready w τ) :
    ∃ v f, Step o ρ w v L k f ∧ Core body o ρ Q i L v ∧ Pay v (bank L k) ∧
      Ready v (shift f ∘ τ) ∧ Yes body o ρ v (tr (shift f ∘ τ) true p) ∧
      ¬No body o ρ v (tr (shift f ∘ τ) true p) := by
  have e : (tr id true p).map τ = tr τ true p := by rw [tr_map,comp_id]
  obtain ⟨v,f,r,h⟩ := decideN body z.lose pay (A := tr τ true p) (by rw [← e,N.depth_map]; exact d)
  rw [tr_map] at h
  have j := shift_ready a r.toKeep
  have u := s.closed r.lose r.paid d b j
  exact ⟨v,f,r,z.move r,r.paid,j,h.resolve_right u,u⟩

theorem double_paid (z : Core body o ρ Q i L w) (pay : Pay w (bank L (k+1)))
    (d : 10 ≤ L) (b : 11 ≤ k) (a : Ready w τ) :
    ∃ v f, Step o ρ w v L k f ∧ Core body o ρ Q i L v ∧ Pay v (bank L k) ∧
      Ready v (shift f ∘ τ) ∧ Yes body o ρ v (tr (shift f ∘ τ) true (Schema.collect (duo 0 1 5))) ∧
      ¬No body o ρ v (tr (shift f ∘ τ) true (Schema.collect (duo 0 1 5))) :=
  (safe_duo (by decide) (by decide) (by decide) (by decide)).paid z pay d b a
end R5KFairParameters
