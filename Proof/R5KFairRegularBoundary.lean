import R5KFairRegularFork
/-! Paid separation between the original and relativised source languages. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairRegular
open R5KFairCompile hiding member
open Function R5KLogic R5KLowerGap R5KFairFamilies
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KLowerRestart.FairRun (X graph)

variable {w : World} {o : OrderD} {ρ : Valuation} {k i L : ℕ} {Q : Declared.Order}
  {F : Set Formula} {p : Formula} {σ : ℕ → Obj}

theorem Columns.ext_negative (c : Columns) (l : Lose o ρ w) (pay : Pay w (bank L (k+1)))
    (d : size Small.extension.form ≤ L) (b : size Small.extension.form < k) :
    ∃ v f τ, Step o ρ w v L k f ∧ Ready v τ ∧ No c.B o ρ v (tr τ true Small.extension.form) ∧
      Trace c.B o ρ L k v (tr τ true Small.extension.form) := by
  obtain ⟨x,a,u,_⟩ := (c.rich (some_name pay)).2 []
  obtain ⟨y,r,t,s⟩ := (c.rich (some_name pay)).2 [x]
  let σ := seed x y
  have rd : Ready w σ := by intro j; by_cases e : j = 1 <;> simp [σ,seed,e,a,r]
  have bad : ¬N.Holds c.ambient σ (tr id true Small.extension.form) := by
    rw [tr_small_real Small.extension.mat,comp_id,Small.spec]
    simp only [σ,seed,update_self,update_of_ne (by decide : (0:ℕ) ≠ 1)]
    intro h
    have e := h (fun _ => iff_of_false (fun k => u k.1) (fun k => t k.1))
    exact s (List.mem_singleton.mpr e.symm)
  obtain ⟨v,f,j,_,n⟩ := c.decide_ready (A := R5KLogic.tr id true Small.extension.form) l pay d b rd
  rw [tr_map,comp_id] at n
  have neg := n.mpr bad
  refine ⟨v,f,_,j,shift_ready rd j.toKeep,neg,?_⟩
  simpa only [tr_map,comp_id] using track (R5KLogic.tr id true Small.extension.form) j.lose
    j.paid d b (shift_ready rd j.toKeep) (by rwa [tr_map,comp_id])

theorem concrete (o : OrderD) (L k : ℕ) (d : size Small.extension.form ≤ L)
    (b : size Small.extension.form < k) :
    ∃ ρ v τ, Lose o ρ v ∧ Pay v (bank L k) ∧ Ready v τ ∧
      No B o ρ v (tr τ true Small.extension.form) ∧ Trace B o ρ L k v (tr τ true Small.extension.form) ∧
      ∀ p, Matrix false p → ¬p.free false 1 → size (Schema.foundation p) ≤ L →
        size (Schema.foundation p) < k → ∀ σ, Ready v σ → ¬No B o ρ v (tr σ true (Schema.foundation p)) := by
  obtain ⟨ρ,_,_,_,_,_,loss,pay,_⟩ := fork o L k
  obtain ⟨v,_,τ,t,a,n,r⟩ := family.ext_negative loss pay d b
  exact ⟨ρ,v,τ,t.lose,t.paid,a,n,r,fun _ m f e h _ j => family.induction_closed _ m f j t.lose t.paid e h⟩

end R5KFairRegular
