import R5KFairMobilePairsGraphs
set_option autoImplicit false
noncomputable section
namespace R5KFairMobilePairs
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobile Point
open R5KLowerRestart.FairRun (X)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded

variable {k i L : ℕ} {w : World} {x : Obj} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}

theorem seed_align (s : Pairs) (i : ℕ) : Aligns s (seed (base 0) (base 1) i)
    (read (seed (atom 0) (atom 1) i)) := by
  refine ⟨id,?_,Raw.act_eq (fun _ _ => rfl) |>.trans ?_⟩
  · by_cases h : i = 1 <;> simp [seed,h,base,Raw.pure,Raw.pts]
  by_cases h : i = 1 <;> simp [seed,h,base]

theorem good_closed (z : Core body o ρ Q i L w) (pay : Pay w (bank L k))
    (d : size Small.good.form ≤ L) (b : size Small.good.form < k) :
    ¬No body o ρ w (tr (seed (atom 0) (atom 1)) true Small.good.form) := by
  have h : N.Holds V (seed (base 0) (base 1)) (tr id true Small.good.form) := by
    simpa [tr_small_real Small.good.mat,Small.spec,seed] using good
  have j : Link k w (tr id true Small.good.form).params (seed (base 0) (base 1))
      (seed (atom 0) (atom 1)) := ⟨_,startBoard ..,fun i _ => seed_align _ i⟩
  simpa only [tr_map,comp_id] using closed (R5KFairFamilies.seed_ready w) j h z.lose pay d b

theorem test_closed (a : Avail w x) (z : Core body o ρ Q i L w) (pay : Pay w (bank L k))
    (d : size Small.surjection.form ≤ L) (b : size Small.surjection.form < k) :
    ¬Yes body o ρ w (tr (update (seed (atom 0) (atom 1)) 2 x) true Small.surjection.form) := by
  obtain ⟨u,s,_,r,e⟩ := back (startBoard (k+1) w) a
  let τ := update (seed (atom 0) (atom 1)) 2 x
  let σ := update (seed (base 0) (base 1)) 2 u
  let A := tr id true (.neg Small.surjection.form)
  have av (j) : Avail w (τ j) := by
    by_cases m : j = 2
    · simpa [τ,m] using a
    rw [show τ j = _ from update_of_ne m _ _]; exact R5KFairFamilies.seed_ready w _
  have j : Link k w A.params σ τ := by
    refine ⟨s,r,fun j _ => ?_⟩
    by_cases m : j = 2
    · simpa [τ,σ,m] using e
    simpa only [σ,τ,update_of_ne m] using seed_align s j
  have t : N.Holds V σ A := by
    unfold A; rw [tr_small_real (Matrix.neg Small.surjection.mat)]
    simpa [Formula.Real,Small.spec,σ,seed] using test u
  intro h
  apply closed av j t z.lose pay _ _
  · unfold A; rw [tr_map,comp_id,No,tr_dual,R5KLogic.tr]; exact h
  · simpa only [A,depth_tr,szNeg] using (show size (.neg Small.surjection.form) ≤ L from by simpa using d)
  simpa only [A,depth_tr,szNeg] using (show size (.neg Small.surjection.form) < k from by simpa using b)

theorem root_closed (z : Core body o ρ Q i L w) (pay : Pay w (bank L k))
    (d : (goal Q).depth ≤ L+1) (b : (goal Q).depth ≤ k) : ¬readout body o ρ Q w := by
  rintro ⟨P,x,e,_,a,h,_⟩
  obtain ⟨u,s,_,r,j⟩ := back (startBoard (k+1) w) a
  let σ : Bool → U := fun b => if b then base 1 else base 0
  have link' : Link k w P.dual.params (extend σ u) (extend R5KFairCompile.initial x) := by
    refine ⟨s,r,?_⟩
    rintro (_|(_|_)) _
    · exact j
    · exact seed_align s 0
    exact seed_align s 1
  have t : N.Holds V (extend σ u) P.dual := by
    rw [N.holds_dual]
    obtain ⟨P',e',_,q⟩ := goal_witness V Q σ
    rw [e] at e'; cases e'
    exact fun m => root Q u (congrFun q u ▸ m)
  rw [e,N.depth] at d b
  apply closed (R5KFairFamilies.initial_ready a) link' t z.lose pay
    (by rw [N.depth_dual]; omega) (by rw [N.depth_dual]; omega)
  rwa [No,N.map_dual,N.dual_dual]
end R5KFairMobilePairs
