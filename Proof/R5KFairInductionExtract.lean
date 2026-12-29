import R5KFairInductionLocal

/-! Combining the two branches using the original paid label. -/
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

theorem keep_no {f : X → X} (t : Step o ρ w v L k f) (d : size q ≤ L)
    (h : No body o ρ w (tr τ true q)) : No body o ρ v (tr (shift f ∘ τ) true q) := by
  have a : (tr τ true q).depth ≤ L := by
    simpa only [tr_map,comp_id] using
      (show ((tr id true q).map τ).depth ≤ L by rw [N.depth_map]; exact d)
  have r := H.carry h t.toKeep (cheap (by simp only [R5KFairCompile.depth,N.depth_dual]; exact a) _)
  simpa only [R5KFairCompile.move,N.map_dual,tr_map] using r

theorem bad_right (a : Ready w τ) (m : Matrix true q)
    (z : Core body o ρ Q i L w) (pay : Pay w (bank L (k+2)))
    (d : size (Schema.foundation q) ≤ L) (b : size (Schema.foundation q) < k+2)
    (h : No body o ρ w (tr τ true (Schema.foundation q))) :
    ∃ v σ x, Core body o ρ Q i L v ∧ Pay v (bank L k) ∧ Ready v σ ∧ Avail v x ∧ Bad σ q x ∧
      No body o ρ v (tr σ true (Schema.foundation q)) := by
  have t := track_source z pay d b a h
  rw [Schema.foundation,Formula.imp,tr,tr,Bool.not_true,Trace] at t
  obtain ⟨v,f,j,s⟩ := t _ (.inr rfl)
  rw [tr_map,tr,Bool.not_false,Formula.all,tr,tr,Bool.not_true,Trace] at s
  obtain ⟨u,g,y,r,l,e⟩ := s
  rw [tr_map,map_lift,tr_inst,tr,Bool.not_false] at e
  have a' := shift_ready (shift_ready a j.toKeep) r.toKeep
  exact ⟨u,_,y,(z.move j).move r,r.paid,a',l,fun p => plain (ready_update a' 0 l) m p e,
    keep_no r d (keep_no j d h)⟩

theorem bad_left (a : Ready w τ) (m : Matrix true q) (fr : ¬q.free false 1)
    (t : Trace body o ρ L k w (tr τ true (Schema.foundation q)))
    (u : Avail w x) (h : Bad τ q x) : ∃ y, member y x ∧ Bad τ q y := by
  cases k with
  | zero => simp [Trace] at t
  | succ k =>
    rw [Schema.foundation,Formula.imp,tr,tr,Bool.not_true,Trace] at t
    obtain ⟨_,f,j,s⟩ := t _ (.inl rfl)
    rw [tr_map] at s
    obtain ⟨y,l,r⟩ := descends (shift_ready a j.toKeep) m fr s (available j.toKeep u)
      (shift_bad j.toKeep a u m h)
    obtain ⟨y',e,rfl⟩ := back j.toKeep u l
    refine ⟨y',e,fun p => r ?_⟩
    have carry := moved (ready_update a 0 (R5KFairAxioms.down u e)) j.toKeep m p
    rwa [comp_update] at carry

/-- Two extra payments suffice to locate an entire nonempty class with no
minimal element. The original source label persists into its world. -/
theorem localize (a : Ready w τ) (m : Matrix true q) (fr : ¬q.free false 1)
    (z : Core body o ρ Q i L w) (pay : Pay w (bank L (k+2)))
    (d : size (Schema.foundation q) ≤ L) (b : size (Schema.foundation q) < k)
    (h : No body o ρ w (tr τ true (Schema.foundation q))) :
    ∃ v σ, Core body o ρ Q i L v ∧ Pay v (bank L k) ∧ Failure v σ q ∧
      No body o ρ v (tr σ true (Schema.foundation q)) ∧
      Trace body o ρ L k v (tr σ true (Schema.foundation q)) := by
  obtain ⟨v,σ,x,c,p,r,u,s,n⟩ := bad_right a m z pay d (by omega) h
  have t := track_source c p d b r n
  exact ⟨v,σ,c,p,⟨r,⟨x,u,s⟩,fun _ => bad_left r m fr t⟩,n,t⟩

end R5KFairInduction
