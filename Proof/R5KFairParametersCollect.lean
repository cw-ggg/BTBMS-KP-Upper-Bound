import R5KFairParametersSeparate

/-! A cover contains every possible witness after any movement. It need
not contain a witness for each input. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairParameters
open R5KFairCompile Function R5KLogic R5KLowerGap
open R5KFairFamilies (Ready shift_ready)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KLowerRestart.FairRun (X)
variable {w v u : World} {f g : X → X} {o : OrderD} {ρ : Valuation} {k L n j : ℕ}
  {τ : ℕ → Obj} {p q : Formula} {x y z : Obj}

theorem chain (h : Keep w v n f) (t : Keep v u j g) : Keep w u 0 (g ∘ f) := by
  have r {x} (m : Pre w w.d.val x) := whole (w := v) (h.mem m)
  exact ⟨⟨fun a => t.mem (r a),fun a b l => t.mono (r a) (r b) (h.mono a b l),
    fun a => (t.left (r a)).trans (h.left a),h.nums.trans t.nums,h.reg.trans t.reg,
    fun a b l e => t.inside (r a) (r b) (l.trans h.reg) (h.inside a b l e)⟩,
    fun _ _ l => (Nat.not_lt_zero _ l).elim⟩

theorem ready_update (a : Ready w τ) (j : ℕ) (r : Avail w x) : Ready w (update τ j x) := by
  intro l; by_cases e : l = j
  · simpa [e] using r
  rw [update_of_ne e]; exact a l

theorem map_lift (τ : ℕ → Obj) (f : X → X) (j : ℕ) :
    Option.map (shift f) ∘ lift τ j = lift (shift f ∘ τ) j := by
  funext l; by_cases h : l = j <;> simp [lift,h]

theorem reflect_sat (a : Ready w τ) (r : Keep w v n f) (m : Matrix true p)
    (h : Sat (shift f ∘ τ) p) : Sat τ p := by
  by_contra b
  have t : N.Holds rel τ (tr id true p.neg) := by rw [tr_small_real (.neg m),comp_id]; exact b
  have u := carried a r (tr_small (.neg m) _ _) t
  rw [tr_small_real (.neg m),comp_id] at u; exact u h

abbrev Holds (p : Formula) (σ : ℕ → Obj) (x y : Obj) := Sat (update (update σ 0 x) 1 y) p

def Bound (p : Formula) (w : World) (τ : ℕ → Obj) (z : Obj) :=
  ∀ {v : World} {f : X → X} {n}, Keep w v n f → ∀ x, member x (τ 2) →
      ∀ y, Holds p (shift f ∘ τ) (shift f x) y → member y (shift f z)

def Covered (p : Formula) := ∀ {w : World} {τ : ℕ → Obj}, Ready w τ → ∃ z, Avail w z ∧ Bound p w τ z

theorem premise_witness (a : Ready w τ) (m : Matrix true p) (h : member x (τ 2))
    (t : Trace body o ρ L k w (tr τ false (.all 0 ((bel 0 2).imp (.ex 1 p))))) :
    ∃ v f y, Keep w v 0 f ∧ Holds p (shift f ∘ τ) (shift f x) y := by
  have ax := down (a 2) h
  cases k with
  | zero => simp [Trace] at t
  | succ k =>
    rw [Formula.all,tr,tr,Bool.not_false,Trace] at t
    obtain ⟨v,f,r,b⟩ := t x ax
    rw [tr_inst,tr_map] at b
    cases k with
    | zero => simp [Trace] at b
    | succ k =>
      rw [tr,Bool.not_true,Formula.imp,tr,tr,Bool.not_false,Trace] at b
      obtain ⟨u,g,d,e|e⟩ := b
      · rw [tr_map,← comp_assoc,shift_comp] at e
        have j := chain r.toKeep d.toKeep
        exfalso
        apply plain (shift_ready (ready_update a 0 ax) j) (Matrix.mem 0 2) _ e
        simpa [Sat,Formula.Real,bel,rel] using (stable j ax (a 2)).mpr h
      cases k with
      | zero => simp [Trace] at e
      | succ k =>
        rw [tr_map,← comp_assoc,shift_comp,tr,Bool.not_true,tr,Trace] at e
        obtain ⟨w',g',y,s,r',e⟩ := e
        rw [tr_map,map_lift,tr_inst,← comp_assoc,shift_comp] at e
        have j := chain (chain r.toKeep d.toKeep) s.toKeep
        refine ⟨_,_,y,j,?_⟩
        rw [comp_update] at e
        by_contra bad
        exact plain (ready_update (ready_update (shift_ready a j) 0 (available j ax)) 1 r') (.neg m) bad e

theorem premise_cap (a : Ready w τ) (m : Matrix true p) (h : Avail w z) (b : Bound p w τ z)
    (r : Keep w v n f) (t : Trace body o ρ L k v
      (tr (shift f ∘ τ) false (.all 0 ((bel 0 2).imp (.ex 1 p))))) :
    ∀ x, member x (τ 2) → ∃ y, member y z ∧ Holds p τ x y := by
  intro x d
  have ax := down (a 2) d
  obtain ⟨_,g,y,j,u⟩ := premise_witness (shift_ready a r) m ((stable r ax (a 2)).mpr d) t
  have c := chain r j
  rw [← comp_assoc,shift_comp,← comp_apply (f := shift g),shift_comp] at u
  obtain ⟨v',e,rfl⟩ := back c h (b c x d y u)
  refine ⟨_,e,reflect_sat (ready_update (ready_update a 0 ax) 1 (down h e)) c m ?_⟩
  rw [comp_update,comp_update]; exact u

def Total (p : Formula) (w : World) (τ : ℕ → Obj) :=
  ∃ z, Avail w z ∧ ∀ x, member x (τ 2) → ∃ y, member y z ∧ Holds p τ x y

def Capped (p : Formula) := ∀ {w : World} {τ : ℕ → Obj}, Ready w τ → Total p w τ

theorem trace_collect (a : Ready w τ) (m : Matrix true p) (fresh : ¬p.free false 3)
    (cap : Covered p ∨ Capped p) : ¬Trace body o ρ L k w (tr τ true (Schema.collect p)) := by
  cases k with
  | zero => simp [Trace]
  | succ k =>
    rw [Schema.collect,Formula.imp,tr,tr,Bool.not_true,Trace]
    intro t
    have total : Total p w τ := by
      rcases cap with b|b
      · obtain ⟨z,j,h⟩ := b a
        obtain ⟨_,_,r,d⟩ := t _ (.inl rfl)
        rw [tr_map] at d
        exact ⟨_,j,premise_cap a m j h r.toKeep d⟩
      exact b a
    obtain ⟨z,h,c⟩ := total
    have small := every_small (by decide : (0 : ℕ) ≠ 2) (Matrix.bd 1 3 (by decide) m)
    obtain ⟨v,g,r,d⟩ := t _ (.inr rfl)
    rw [tr_map] at d
    have e : Sat (update τ 3 z) (every 0 2 (bounded 1 3 p)) := by
      simp (disch := decide) only [Sat,every_real,bounded,bel,Formula.Real,update_self,update_of_ne,
        update_comm (show (3 : ℕ) ≠ 0 by decide),update_comm (show (3 : ℕ) ≠ 1 by decide),
        Formula.real_update fresh]
      exact c
    have u : N.Holds rel (update τ 3 z) (tr id true (every 0 2 (bounded 1 3 p))) := by
      rw [tr_small_real small,comp_id]; exact e
    have l := carried (ready_update a 3 h) r.toKeep (tr_small small _ _) u
    rw [tr_small_real small,comp_id,comp_update] at l
    exact exists_plain (shift_ready a r.toKeep) small ⟨_,available r.toKeep h,l⟩ d
end R5KFairParameters
