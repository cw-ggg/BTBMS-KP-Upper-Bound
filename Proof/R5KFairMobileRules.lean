import R5KFairMobileReflect
set_option autoImplicit false
noncomputable section
namespace R5KFairMobile
open Function R5KFairCompile R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KLowerRestart.FairRun (X)

variable {α : Type} {w v : World} {B : Body} {o : OrderD} {ρ : Valuation}
  {k L j : ℕ} {τ : ℕ → Obj} {p q : Formula} {s : Bool} {x : Obj} {f : X → X}

theorem depth_tr (σ : ℕ → α) (t : Bool) (p : Formula) : (tr σ t p).depth = size p := by
  have d := N.depth_map σ (tr id true p)
  rw [tr_map,comp_id] at d
  cases t
  · rw [← show (!true) = false from rfl,← tr_dual,N.depth_dual]; exact d
  exact d

@[simp] theorem szEx : size (.ex j p) = size p + 1 := by
  rw [← depth_tr id true,tr,N.depth,depth_tr]
@[simp] theorem szNeg : size (.neg p) = size p := by rw [← depth_tr id true,tr,depth_tr]
@[simp] theorem szAnd : size (.and p q) = max (size p) (size q) + 1 := by
  rw [← depth_tr id true,tr,N.depth,depth_tr,depth_tr]
@[simp] theorem szBel {i : ℕ} : size (bel i j) = 0 := by rw [size,bel,tr,N.depth]
@[simp] theorem szAll : size (.all j p) = size p + 1 := by simp [Formula.all]
@[simp] theorem szImp : size (.imp p q) = max (size p) (size q) + 1 := by simp [Formula.imp]
@[simp] theorem szBound {i : ℕ} : size (bounded i j p) = size p + 1 + 1 := by simp [bounded]

abbrev Deny (B : Body) (o : OrderD) (ρ : Valuation) (w : World) (τ : ℕ → Obj)
    (s : Bool) (p : Formula) := No B o ρ w (tr τ s p)

theorem carry (n : Deny B o ρ w τ s p) (t : Step o ρ w v L k f) (d : size p ≤ L) :
    Deny B o ρ v (shift f ∘ τ) s p := by
  have h := H.carry n t.toKeep (cheap (by rw [depth,N.depth_dual,depth_tr]; exact d) _)
  rwa [R5KFairCompile.move,N.map_dual,tr_map] at h

theorem bothOr {A C : N Obj} (l : Lose o ρ w) (pay : Pay w (bank L (k+2)))
    (n : No B o ρ w (.bin false A C)) (d : (N.bin false A C).depth ≤ L) :
    ∃ v f, Step o ρ w v L k f ∧ No B o ρ v (A.map (shift f)) ∧ No B o ρ v (C.map (shift f)) := by
  obtain ⟨u,g,j,a⟩ := useOr l pay n d (.inl rfl)
  have b := H.carry n j.toKeep (cheap (by rw [depth,N.depth_dual]; exact d) _)
  rw [R5KFairCompile.move,N.map_dual,N.map] at b
  obtain ⟨v,h,i,c⟩ := useOr j.lose j.paid b (by simpa only [N.depth,N.depth_map] using d) (.inr rfl)
  have t : Step o ρ w v L k (h ∘ g) := by
    refine ⟨⟨⟨fun m => i.mem (whole (j.mem m)),fun a b u => i.mono (whole (j.mem a))
        (whole (j.mem b)) (j.mono a b u),fun m => (i.left (whole (j.mem m))).trans (j.left m),
      j.nums.trans i.nums,j.reg.trans i.reg,fun a b r e => i.inside (whole (j.mem a))
        (whole (j.mem b)) (r.trans j.reg) (j.inside a b r e)⟩,?_⟩,i.lose,i.paid⟩
    intro x r m b t e
    exact i.terminal (j.mem (whole m)) (b.trans j.reg) t (j.terminal m b (by unfold bank at *; omega) e)
  rw [N.depth] at d
  have a' := H.carry a i.toKeep (cheap (by rw [depth,N.depth_dual,N.depth_map]; omega) _)
  rw [R5KFairCompile.move,N.map_dual,N.map_map,shift_comp] at a'
  rw [N.map_map,shift_comp] at c
  exact ⟨_,_,t,a',c⟩

theorem breakImp (l : Lose o ρ w) (pay : Pay w (bank L (k+2)))
    (n : Deny B o ρ w τ true (p.imp q)) (d : size (p.imp q) ≤ L) :
    ∃ v f, Step o ρ w v L k f ∧ Deny B o ρ v (shift f ∘ τ) false p ∧
      Deny B o ρ v (shift f ∘ τ) true q := by
  rw [Deny,tr_imp] at n
  rw [← depth_tr τ true,tr_imp] at d
  obtain ⟨_,_,t,a,b⟩ := bothOr l pay n d
  rw [tr_map] at a b
  exact ⟨_,_,t,a,b⟩

theorem useWitness (l : Lose o ρ w) (pay : Pay w (bank L (k+1)))
    (n : Deny B o ρ w τ true (.ex j p)) (d : size (.ex j p) ≤ L) (a : Avail w x) :
    ∃ v f, Step o ρ w v L k f ∧ Deny B o ρ v (shift f ∘ update τ j x) true p := by
  rw [Deny,tr] at n
  rw [← depth_tr τ true,tr] at d
  obtain ⟨_,_,t,b⟩ := useEx l pay n d a
  rw [tr_inst,tr_map] at b
  exact ⟨_,_,t,b⟩

theorem getWitness (l : Lose o ρ w) (pay : Pay w (bank L (k+1)))
    (n : Deny B o ρ w τ false (.ex j p)) (d : size (.ex j p) ≤ L) :
    ∃ v f y, Step o ρ w v L k f ∧ Avail v y ∧ Deny B o ρ v (update (shift f ∘ τ) j y) false p := by
  rw [Deny,tr] at n
  rw [← depth_tr τ false,tr] at d
  obtain ⟨_,f,t,_,a,b⟩ := splitForall l pay n d
  have e : Option.map (shift f) ∘ lift τ j = lift (shift f ∘ τ) j := by rw [lift,comp_update]; rfl
  rw [tr_map,e,tr_inst] at b
  exact ⟨_,_,_,t,a,b⟩

theorem splitPair (l : Lose o ρ w) (pay : Pay w (bank L (k+1)))
    (n : Deny B o ρ w τ true (.and p q)) (d : size (.and p q) ≤ L) :
    ∃ v f, Step o ρ w v L k f ∧ (Deny B o ρ v (shift f ∘ τ) true p ∨
      Deny B o ρ v (shift f ∘ τ) true q) := by
  rw [Deny,tr] at n
  rw [← depth_tr τ true,tr] at d
  obtain ⟨_,_,t,b⟩ := splitAnd l pay n d
  rw [tr_map,tr_map] at b
  exact ⟨_,_,t,b⟩
end R5KFairMobile
