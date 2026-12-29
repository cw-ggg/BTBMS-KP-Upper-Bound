import R5KFairInductionExtract

/-! Paid descent for unrestricted matrices, with no truth predicate. -/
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

abbrev Deny (o : OrderD) (ρ : Valuation) (w : World) (τ : ℕ → Obj) (q : Formula) :=
  No body o ρ w (tr τ true q)

abbrev Counter (o : OrderD) (ρ : Valuation) (w : World) (τ : ℕ → Obj) (q : Formula) (x : Obj) :=
  Deny o ρ w (update τ 0 x) q

theorem depth_eq {α : Type} (σ : ℕ → α) (s : Bool) (p : Formula) :
    (tr σ s p).depth = size p := by
  have e := N.depth_map σ (tr id true p)
  rw [tr_map,comp_id] at e
  cases s
  · rw [← show (tr σ true p).dual = tr σ false p from tr_dual _ true _,N.depth_dual]; exact e
  exact e

theorem cost (p : Formula) : size (Schema.foundation p) = size p + 5 := by
  unfold size Schema.foundation Formula.imp Formula.all
  simp only [tr,N.depth,Bool.not_true,Bool.not_false,bel]
  simp only [depth_eq]; omega

theorem keep_counter {f : X → X} (t : Step o ρ w v L k f) (d : size q ≤ L)
    (h : Counter o ρ w τ q x) : Counter o ρ v (shift f ∘ τ) q (shift f x) := by
  have r := keep_no t d h
  rw [comp_update] at r; exact r

theorem ignore (τ : ℕ → Obj) (x y : Obj) (fr : ¬q.free false 1) (s : Bool) :
    tr (update (update τ 1 x) 0 y) s q = tr (update τ 0 y) s q := by
  rw [update_comm (by decide : (1 : ℕ) ≠ 0)]
  exact tr_congr _ fun i m => update_of_ne (fun (e : i = 1) => fr (e ▸ m)) _ _

theorem start_counter (a : Ready w τ) (z : Core body o ρ Q i L w) (pay : Pay w (bank L (k+2)))
    (d : size (Schema.foundation q) ≤ L) (h : Deny o ρ w τ (Schema.foundation q)) :
    ∃ v σ x, Core body o ρ Q i L v ∧ Pay v (bank L k) ∧ Ready v σ ∧ Avail v x ∧
      Deny o ρ v σ (Schema.foundation q) ∧ Counter o ρ v σ q x := by
  have cap := (depth_eq τ true (Schema.foundation q)).trans_le d
  have orig := h
  rw [Deny,Schema.foundation,Formula.imp,tr,tr,Bool.not_true] at h
  obtain ⟨_,f,j,t⟩ := useOr z.lose pay h cap (.inr rfl)
  rw [tr_map,tr,Bool.not_false,Formula.all,tr,tr,Bool.not_true] at t
  have limit : (tr (shift f ∘ τ) true (.all 0 q)).depth ≤ L := by
    rw [Formula.all,tr,tr,N.depth,tr,depth_eq]
    rw [cost] at d; omega
  obtain ⟨v,g,r,y,u,b⟩ := splitForall j.lose j.paid t limit
  rw [tr_map,map_lift,tr_inst,tr,Bool.not_false] at b
  exact ⟨v,_,y,(z.move j).move r,r.paid,shift_ready (shift_ready a j.toKeep) r.toKeep,u,
    keep_no r d (keep_no j d orig),b⟩

theorem not_at (l : Lose o ρ w) (pay : Pay w (bank L (k+2))) (u : Avail w x)
    (d : size q+2 ≤ L) (fr : ¬q.free false 1) (n : Counter o ρ w τ q x)
    (h : No body o ρ w (tr (update τ 1 x) false (atPoint q))) : False := by
  have cap : (tr (update τ 1 x) false (atPoint q)).depth ≤ L := by
    rw [atPoint,tr,N.depth,tr,N.depth,tr,N.depth,depth_eq]; omega
  rw [atPoint,tr] at h
  obtain ⟨v,f,j,y,b,s⟩ := splitForall l pay h cap
  rw [tr_map,map_lift,tr_inst,tr,tr,comp_update,ignore _ _ _ fr,update_self,
    update_of_ne (by decide : (1 : ℕ) ≠ 0),update_self] at s
  have r := available j.toKeep u
  have dep : (N.bin false (N.atom false true y (shift f x))
      (tr (update (shift f ∘ τ) 0 y) false q)).depth ≤ L := by
    rw [N.depth,N.depth,depth_eq]; omega
  obtain ⟨_,g,t,eq⟩ := useOr j.lose j.paid s dep (.inl rfl)
  have e := faithful t.toKeep b r (equality (B := body) t.lose (available t.toKeep b) (available t.toKeep r) eq)
  subst y
  obtain ⟨_,g,t,h⟩ := useOr j.lose j.paid s dep (.inr rfl)
  rw [tr_map,comp_update,No,tr_dual,Bool.not_false] at h
  have z := keep_counter t (by omega : size q ≤ L) (keep_counter j (by omega) n)
  exact conflict t.lose h z
/-- The first three transitions force a negative bounded premise. -/
theorem to_pred (l : Lose o ρ w) (pay : Pay w (bank L (k+5))) (u : Avail w x)
    (d : size (Schema.foundation q) ≤ L) (fr : ¬q.free false 1) (n : Counter o ρ w τ q x)
    (h : Deny o ρ w τ (Schema.foundation q)) :
    ∃ v a c f g j, Step o ρ w v L (k+4) f ∧ Step o ρ v a L (k+3) g ∧ Step o ρ a c L (k+2) j ∧
      No body o ρ c (tr (update (shift j ∘ shift g ∘ shift f ∘ τ) 1
        (shift j (shift g (shift f x)))) true (predAll q)) := by
  have cap := (depth_eq τ true (Schema.foundation q)).trans_le d
  rw [cost] at d
  have small : size q ≤ L := by omega
  rw [Deny,Schema.foundation,Formula.imp,tr,tr,Bool.not_true] at h
  obtain ⟨v,f,t,r⟩ := useOr l pay h cap (.inl rfl)
  rw [tr_map] at r
  change No body o ρ v (tr (shift f ∘ τ) false (progress q)) at r
  have dep : (tr (shift f ∘ τ) false (progress q)).depth ≤ L := by
    unfold progress atPoint predAll Formula.all Formula.imp
    simp only [tr,N.depth,bel]; simp only [depth_eq]; omega
  rw [progress,Formula.all,tr,tr,Bool.not_false] at r
  obtain ⟨a,g,j,s⟩ := useEx t.lose t.paid r dep (available t.toKeep u)
  rw [tr_inst,tr_map,comp_update,tr,Bool.not_true] at s
  have dep' : (tr (update (shift g ∘ shift f ∘ τ) 1 (shift g (shift f x))) false
      ((predAll q).imp (atPoint q))).depth ≤ L := by
    unfold atPoint predAll Formula.all Formula.imp
    simp only [tr,N.depth,bel]; simp only [depth_eq]; omega
  rw [Formula.imp,tr,tr,Bool.not_false] at s
  obtain ⟨c,b,p,e|e⟩ := splitAnd j.lose j.paid s dep'
  · rw [tr_map,comp_update] at e
    exact ⟨_,_,_,_,_,_,t,j,p,e⟩
  rw [tr_map,comp_update,tr,Bool.not_true] at e
  exact (not_at p.lose p.paid (available p.toKeep (available j.toKeep (available t.toKeep u)))
    (by omega) fr (keep_counter p small (keep_counter j small (keep_counter t small n))) e).elim
/-- The last two transitions expose a bad member. Both consequences of
the intermediate disjunction can be tested with the same last payment. -/
theorem from_pred (l : Lose o ρ w) (pay : Pay w (bank L (k+2))) (u : Avail w x)
    (d : size q + 2 ≤ L) (fr : ¬q.free false 1)
    (h : No body o ρ w (tr (update τ 1 x) true (predAll q))) :
    ∃ v a f g y, Step o ρ w v L (k+1) f ∧ Step o ρ v a L k g ∧ Avail a y ∧
      member y (shift g (shift f x)) ∧ Counter o ρ a (shift g ∘ shift f ∘ τ) q y := by
  have dep : (tr (update τ 1 x) true (predAll q)).depth ≤ L := by
    unfold predAll Formula.all Formula.imp
    simp only [tr,N.depth,bel]; simp only [depth_eq]; omega
  rw [predAll,Formula.all,tr,tr,Bool.not_true] at h
  obtain ⟨v,f,j,y,b,s⟩ := splitForall l pay h dep
  rw [tr_map,map_lift,tr_inst,tr,Bool.not_false,Formula.imp,tr,tr,Bool.not_true,
    bel,tr,tr,Bool.not_false,comp_update,ignore _ _ _ fr,update_self,
    update_of_ne (by decide : (1 : ℕ) ≠ 0),update_self] at s
  have r := available j.toKeep u
  have dep' : (N.bin false (N.atom false false y (shift f x))
      (tr (update (shift f ∘ τ) 0 y) true q)).depth ≤ L := by
    rw [N.depth,N.depth,depth_eq]; omega
  obtain ⟨_,g,t,m⟩ := useOr j.lose j.paid s dep' (.inl rfl)
  obtain ⟨_,_,p,_,_,e⟩ := expose t.lose m
  have old := (stable t.toKeep b r).mp ((stable p (available t.toKeep b) (available t.toKeep r)).mp e)
  obtain ⟨_,g,t,h⟩ := useOr j.lose j.paid s dep' (.inr rfl)
  rw [tr_map,comp_update] at h
  exact ⟨_,_,_,_,_,j,t,available t.toKeep b,(stable t.toKeep b r).mpr old,h⟩

end R5KFairInduction
