import R5KFairMobileRules
set_option autoImplicit false
noncomputable section
namespace R5KFairMobile
open Function R5KFairCompile R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KLowerRestart.FairRun (X)

variable {w v : World} {B : Body} {o : OrderD} {ρ : Valuation} {c : X}
  {k L : ℕ} {τ : ℕ → Obj} {p : Formula} {x y : Obj} {f : X → X}

def cut (c : X) : Obj := (0,[c])
@[simp] theorem cut_map (c : X) (f : X → X) : shift f (cut c) = cut (f c) := rfl

def Low (B : Body) := ∀ v h x y c, B v h x y → Below y c → Below x c
def Full (B : Body) := ∀ v h x c, Below x c → B v h x (cut c)

structure Pin (w : World) (L : ℕ) (c : X) : Prop where
  mem : c ∈ w.S
  reg : bank L 4 ≤ w.L
  edge : Edge (bank L 4) c w.d.val

theorem Pin.move (a : Pin w L c) (t : Step o ρ w v L k f) (b : 4 ≤ k) : Pin v L (f c) :=
  ⟨t.mem (whole a.mem),a.reg.trans t.reg,t.terminal a.mem a.reg (by unfold bank; omega) a.edge⟩

def Under (w : World) (τ : ℕ → Obj) (c : X) := ∀ j, Avail w (τ j) ∧ Below (τ j) c

theorem Under.move (h : Under w τ c) (m : c ∈ w.S) (t : Step o ρ w v L k f) :
    Under v (shift f ∘ τ) (f c) := fun j => ⟨available t.toKeep (h j).1,
      (h j).2.move (h j).1 m t.toKeep⟩

theorem opposite (l : Lose o ρ w) (a : Deny B o ρ w τ true p)
    (b : Deny B o ρ w τ false p) : False := by
  apply conflict l a
  change Yes B o ρ w (tr τ true p).dual.dual
  rw [N.dual_dual]
  rwa [Deny,No,tr_dual] at b

theorem noBelow (full : Full B) (l : Lose o ρ w) (pay : Pay w (bank L 1))
    (a : Avail w x) (m : c ∈ w.S) (b : Below x c)
    (n : No B o ρ w (.atom true false x (cut c))) : False := by
  obtain ⟨_,_,t,d⟩ := fail (B := B) (t := .src (.atom true false x (cut c))) l pay
    (Nat.lt_succ_self (bank L 0)) (by change 2*0+2 < bank L 0; unfold bank; omega) n
  exact d (full _ _ _ _ (b.move a m t.toKeep))

theorem noRow (full : Full B) (l : Lose o ρ w) (pay : Pay w (bank L 3))
    (d : size p + 2 ≤ L) (a : Avail w y) (m : τ 3 = cut c) (r : c ∈ w.S) (b : Below y c)
    (n : Deny B o ρ w τ true (bounded 1 3 p))
    (u : Deny B o ρ w (update τ 1 y) false p) : False := by
  unfold bounded at n
  obtain ⟨_,f,t,i⟩ := useWitness l pay n (by simp; omega) a
  obtain ⟨_,g,j,k|k⟩ := splitPair t.lose t.paid i (by simp; omega)
  · simp (disch := decide) only [Deny,bel,tr,comp_apply,update_self,update_of_ne,m,cut_map] at k
    have e := t.mem (whole r)
    have y' := available t.toKeep a
    exact noBelow full j.lose j.paid (available j.toKeep y') (j.mem (whole e))
      ((b.move a r t.toKeep).move y' e j.toKeep) k
  exact opposite j.lose k (carry (carry u t (by omega)) j (by omega))

/-- The new witness need not be bounded at the world where it was found. -/
theorem joinWitness (full : Full B) (l : Lose o ρ w) (pin : Pin w L c)
    (d : size p + 2 ≤ L) (fr : ¬p.free false 3) (h : Under w τ c) (a : Avail w y)
    (n : Deny B o ρ w (update τ 3 (cut c)) true (bounded 1 3 p))
    (u : Deny B o ρ w (update τ 1 y) false p) : False := by
  obtain ⟨v,f,g,hf,hg,_,dt,nums,pay,eq,late⟩ := double pin.mem pin.edge
    (Nat.lt_succ_self (bank L 3)) ((Nat.le_succ _).trans pin.reg)
  have lv := l.down dt.le nums
  have sf : Step o ρ w v L 3 f := ⟨hf,lv,pay⟩
  have sg : Step o ρ w v L 3 g := ⟨hg,lv,pay⟩
  have below : Below (shift f y) (g c) := by
    intro x m; obtain ⟨t,b,rfl⟩ := List.mem_map.mp m; exact late t (a _ b)
  apply noRow full lv pay d (available hf a) (by simp) (hg.mem (whole pin.mem)) below
    (carry n sg (by simp; omega))
  have same : shift f ∘ τ = shift g ∘ τ := funext fun i => shift_same (h i).1 (h i).2 eq
  have j := carry u sf (by omega)
  rw [comp_update,same,Deny] at j
  rw [Deny,comp_update]
  apply (show tr (update (update (shift g ∘ τ) 3 (shift g (cut c))) 1 (shift f y)) false p =
      tr (update (shift g ∘ τ) 1 (shift f y)) false p from tr_congr _ (by
        intro i b; have ne : i ≠ 3 := by rintro rfl; exact fr b
        by_cases e : i = 1
        · simp [e]
        rw [update_of_ne e,update_of_ne e,update_of_ne ne])).symm ▸ j

theorem want (full : Full B) (l : Lose o ρ w) (pay : Pay w (bank L 5)) (pin : Pin w L c)
    (d : size p + 2 ≤ L) (fr : ¬p.free false 3) (h : Under w τ c)
    (n : Deny B o ρ w (update τ 3 (cut c)) true (bounded 1 3 p))
    (u : Deny B o ρ w τ false (.ex 1 p)) : False := by
  obtain ⟨_,_,_,t,a,j⟩ := getWitness l pay u (by simp; omega)
  apply joinWitness full t.lose (pin.move t le_rfl) d fr (h.move pin.mem t) a _ j
  simpa only [comp_update,cut_map] using carry n t (by simp; omega)
end R5KFairMobile
