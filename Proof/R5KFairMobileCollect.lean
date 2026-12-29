import R5KFairMobileJoin
set_option autoImplicit false
noncomputable section
namespace R5KFairMobile
open Function R5KFairCompile R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KLowerRestart.FairRun (X)

variable {w v : World} {B : Body} {o : OrderD} {ρ : Valuation} {c : X}
  {k L : ℕ} {τ : ℕ → Obj} {p : Formula} {x y : Obj} {f : X → X}

abbrev total (p : Formula) := Formula.all 0 ((bel 0 2).imp (.ex 1 p))
abbrev covers (p : Formula) := Formula.all 0 ((bel 0 2).imp (bounded 1 3 p))

theorem input (full : Full B) (l : Lose o ρ w) (pay : Pay w (bank L 6)) (pin : Pin w L c)
    (d : size p + 2 ≤ L) (fr : ¬p.free false 3) (h : Under w τ c)
    (n : Deny B o ρ w (update τ 3 (cut c)) true (bounded 1 3 p))
    (b : Deny B o ρ w τ false (bel 0 2))
    (u : Deny B o ρ w τ false ((bel 0 2).imp (.ex 1 p))) : False := by
  change Deny B o ρ w τ true (.and (bel 0 2) (.neg (.ex 1 p))) at u
  obtain ⟨_,_,t,j|j⟩ := splitPair l pay u (by simp; omega)
  · exact opposite t.lose j (carry b t (by simp))
  apply want full t.lose t.paid (pin.move t (by decide)) d fr (h.move pin.mem t) _ j
  simpa only [comp_update,cut_map] using carry n t (by simp; omega)

theorem boundInput (low : Low B) (l : Lose o ρ w) (a : Avail w x) (m : c ∈ w.S)
    (h : Avail w y) (b : Below y c) (n : No B o ρ w (.atom false false x y)) : Below x c := by
  obtain ⟨_,_,t,_,_,j⟩ := expose l n
  exact Below.back a m t (low _ _ _ _ _ j (b.move h m t))

theorem domain (full : Full B) (l : Lose o ρ w) (pay : Pay w (bank L 7)) (pin : Pin w L c)
    (d : size p + 3 ≤ L) (fr : ¬p.free false 3) (h : Under w τ c)
    (a : Avail w x) (j : Below x c)
    (n : Deny B o ρ w (update (update τ 0 x) 3 (cut c)) true (bounded 1 3 p))
    (b : Deny B o ρ w (update τ 0 x) false (bel 0 2))
    (u : Deny B o ρ w τ false (total p)) : False := by
  change Deny B o ρ w τ true (.ex 0 (.neg ((bel 0 2).imp (.ex 1 p)))) at u
  obtain ⟨_,_,t,q⟩ := useWitness l pay u (by simp; omega) a
  have hx : Under w (update τ 0 x) c := by
    intro i; by_cases e : i = 0
    · simpa only [e,update_self] using (show Avail w x ∧ Below x c from ⟨a,j⟩)
    rw [update_of_ne e]; exact h i
  apply input full t.lose t.paid (pin.move t (by decide)) (by omega) fr (hx.move pin.mem t) _
    (carry b t (by simp)) q
  rw [← cut_map,← comp_update]
  exact carry n t (by simp; omega)

theorem challenge (low : Low B) (full : Full B) (l : Lose o ρ w) (pay : Pay w (bank L 9))
    (pin : Pin w L c) (d : size p + 3 ≤ L) (fr : ¬p.free false 3) (h : Under w τ c)
    (a : Avail w x)
    (n : Deny B o ρ w (update (update τ 3 (cut c)) 0 x) true ((bel 0 2).imp (bounded 1 3 p)))
    (u : Deny B o ρ w τ false (total p)) : False := by
  obtain ⟨v,g,t,b,r⟩ := breakImp l pay n (by simp; omega)
  have hv := h.move pin.mem t
  have pin' := pin.move t (by decide)
  have ax := available t.toKeep a
  have m : Deny B o ρ v (update (shift g ∘ τ) 0 (shift g x)) false (bel 0 2) := by
    simpa (disch := decide) only [Deny,bel,tr,comp_apply,update_self,update_of_ne] using b
  have j : Below (shift g x) (g c) := by
    apply boundInput low t.lose ax pin'.mem (hv 2).1 (hv 2).2
    simpa (disch := decide) only [Deny,bel,tr,comp_apply,update_self,update_of_ne] using m
  apply domain full t.lose t.paid pin' d fr hv ax j _ m (carry u t (by simp [total]; omega))
  rw [comp_update,comp_update,cut_map,update_comm (by decide : (3:ℕ) ≠ 0)] at r
  exact r

theorem cover (low : Low B) (full : Full B) (l : Lose o ρ w) (pay : Pay w (bank L 10))
    (pin : Pin w L c) (d : size p + 4 ≤ L) (fr : ¬p.free false 3) (h : Under w τ c)
    (n : Deny B o ρ w (update τ 3 (cut c)) true (covers p))
    (u : Deny B o ρ w τ false (total p)) : False := by
  change Deny B o ρ w (update τ 3 (cut c)) false
    (.ex 0 (.neg ((bel 0 2).imp (bounded 1 3 p)))) at n
  obtain ⟨_,_,_,t,a,q⟩ := getWitness l pay n (by simp; omega)
  rw [comp_update,cut_map] at q
  exact challenge low full t.lose t.paid (pin.move t (by decide)) (by omega) fr (h.move pin.mem t)
    a q (carry u t (by simp [total]; omega))

theorem useCut (low : Low B) (full : Full B) (l : Lose o ρ w) (pay : Pay w (bank L 11))
    (pin : Pin w L c) (d : size p + 5 ≤ L) (fr : ¬p.free false 3) (h : Under w τ c)
    (n : Deny B o ρ w τ true (.ex 3 (covers p)))
    (u : Deny B o ρ w τ false (total p)) : False := by
  have av : Avail w (cut c) := by simpa [Avail,cut] using pin.mem
  obtain ⟨_,_,t,j⟩ := useWitness l pay n (by simp [covers]; omega) av
  rw [comp_update,cut_map] at j
  exact cover low full t.lose t.paid (pin.move t (by decide)) (by omega) fr (h.move pin.mem t)
    j (carry u t (by simp [total]; omega))

@[simp] theorem szCollect : size (Schema.collect p) = size p + 6 := by
  simp [Schema.collect]

/-- No semantic hypothesis on the matrix. It need not be bounded. -/
theorem collect (low : Low B) (full : Full B) (l : Lose o ρ w) (pay : Pay w (bank L 14))
    (d : size (Schema.collect p) ≤ L) (fr : ¬p.free false 3) (h : ∀ j, Avail w (τ j)) :
    ¬No B o ρ w (tr τ true (Schema.collect p)) := by
  intro n
  change Deny B o ρ w τ true ((total p).imp (.ex 3 (covers p))) at n
  obtain ⟨v,g,t,u,r⟩ := breakImp l pay n d
  obtain ⟨z,f,c,a⟩ := fresh t.paid (Nat.lt_succ_self (bank L 11))
  have j : Step o ρ v z L 11 f := ⟨a.toKeep,t.lose.down a.lt.le a.same,a.paid⟩
  have k : bank L 4 ≤ bank L 11 := by unfold bank; omega
  have pin : Pin z L c := ⟨a.memx,k.trans a.registered,lower a.edge k⟩
  rw [szCollect] at d
  have ready : Under z (shift f ∘ shift g ∘ τ) c := by
    intro i; have b := available t.toKeep (h i)
    refine ⟨available a.toKeep b,?_⟩
    intro y m; obtain ⟨x,e,rfl⟩ := List.mem_map.mp m; exact a.late (b x e)
  exact useCut low full j.lose j.paid pin (by omega) fr ready
    (carry r j (by simp [covers]; omega)) (carry u j (by simp [total]; omega))

variable {Q : Declared.Order} {i : ℕ}

theorem paid (low : Low B) (full : Full B) (z : Core B o ρ Q i L w) (pay : Pay w (bank L 15))
    (d : size (Schema.collect p) ≤ L) (fr : ¬p.free false 3) (h : ∀ j, Avail w (τ j)) :
    ∃ v f, Step o ρ w v L 14 f ∧ Core B o ρ Q i L v ∧ Pay v (bank L 14) ∧
      Yes B o ρ v (tr (shift f ∘ τ) true (Schema.collect p)) ∧
      ¬No B o ρ v (tr (shift f ∘ τ) true (Schema.collect p)) := by
  obtain ⟨_,_,t,a⟩ := decideN B z.lose pay (A := tr τ true (Schema.collect p))
    (by rwa [depth_tr])
  rw [tr_map] at a
  have j := collect low full t.lose t.paid d fr (fun i => available t.toKeep (h i))
  exact ⟨_,_,t,z.move t,t.paid,a.resolve_right j,j⟩
end R5KFairMobile
