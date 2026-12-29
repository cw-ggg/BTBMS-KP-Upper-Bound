import R5KFairFamiliesGraphs

/-! From truth of a bounded formula on available parameters to exclusion
of its negative paid trace. Both guards use the actual shifted witness. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairFamilies
open R5KFairCompile Function R5KLogic R5KLowerGap
open R5KLowerRestart.FairRun (X)
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OneY.PairPTO.ACA.Second R4Logic

variable {α : Type} {w v : World} {f : X → X} {q : ℕ} {σ : α → Obj} {u : Obj}
  {A : N α} {o : OrderD} {ρ : Valuation} {k L : ℕ}

abbrev Ready (w : World) (σ : α → Obj) := ∀ i, Avail w (σ i)

theorem extend_ready (a : Ready w σ) (m : Avail w u) : Ready w (extend σ u) := by
  intro i; cases i with
  | none => exact m
  | some i => exact a i

theorem shift_ready (a : Ready w σ) (t : Keep w v q f) : Ready v (shift f ∘ σ) :=
  fun i => available t (a i)

theorem carried (a : Ready w σ) (t : Keep w v q f) (sm : A.SmallN)
    (h : N.Holds rel σ A) : N.Holds rel (shift f ∘ σ) A := by
  induction sm with
  | @atom α s e x y =>
    have eq : shift f (σ x) = shift f (σ y) ↔ σ x = σ y :=
      ⟨faithful t (a x) (a y),congrArg _⟩
    cases e <;> cases s <;>
      simpa only [N.Holds,sign,Bool.false_eq_true,if_true,if_false,comp_apply,
        OmegaY.PTO.Gap.Reduct.Mem,rel,stable t (a x) (a y),eq] using h
  | @bin α B C s _ _ ih jh =>
    cases s
    · exact Or.imp (ih a) (jh a) h
    exact ⟨ih a h.1,jh a h.2⟩
  | @guard α s x P _ ih =>
    have e (z : Obj) : shift f ∘ extend σ z = extend (shift f ∘ σ) (shift f z) := by
      funext i; cases i <;> rfl
    cases s
    · change ∀ z, ¬member z (shift f (σ x)) ∨ N.Holds rel (extend _ z) P
      change ∀ z, ¬member z (σ x) ∨ N.Holds rel (extend _ z) P at h
      intro z
      by_cases b : member z (shift f (σ x))
      · obtain ⟨y,m,rfl⟩ := back t (a x) b
        exact .inr (e y ▸ ih (extend_ready a (down (a x) m)) ((h y).resolve_left (not_not.mpr m)))
      exact .inl b
    change ∃ z, member z (σ x) ∧ N.Holds rel (extend _ z) P at h
    obtain ⟨y,m,p⟩ := h
    have ay := down (a x) m
    exact ⟨_,(stable t ay (a x)).mpr m,e y ▸ ih (extend_ready a ay) p⟩

theorem exclude (a : Ready w σ) (sm : A.SmallN) (h : N.Holds rel σ A) :
    ¬Trace body o ρ L k w (A.map σ) := by
  induction k generalizing α w with
  | zero => simp [Trace]
  | succ k ih =>
    intro trc
    cases A with
    | atom s e x y =>
      rw [N.map] at trc
      cases e <;> cases s
      · obtain ⟨_,_,t,_,_,p⟩ := trc; exact h ((stable t (a x) (a y)).mp p)
      · obtain ⟨_,_,t,p⟩ := trc; exact p ((stable t.toKeep (a x) (a y)).mpr h)
      · rw [Trace] at trc; exact h trc
      rw [Trace] at trc; exact trc h
    | bin s B C =>
      obtain ⟨l,r⟩ := N.small_bin_iff.mp sm
      have next {D : N α} (small : D.SmallN) (hold : N.Holds rel σ D) {u : World} {g : X → X}
          (t : Step o ρ w u L k g) : ¬Trace body o ρ L k u ((D.map σ).map (shift g)) := by
        rw [N.map_map]; exact ih (shift_ready a t.toKeep) small (carried a t.toKeep small hold)
      rw [N.map] at trc
      cases s
      · rw [Trace] at trc
        change N.Holds rel σ B ∨ N.Holds rel σ C at h
        rcases h with h|h
        · obtain ⟨_,_,t,p⟩ := trc _ (.inl rfl); exact next l h t p
        obtain ⟨_,_,t,p⟩ := trc _ (.inr rfl); exact next r h t p
      obtain ⟨_,_,t,p|p⟩ := trc
      · exact next l h.1 t p
      exact next r h.2 t p
    | quant s P =>
      obtain ⟨x,M,rfl,m⟩ := N.small_quant_iff.mp sm
      have sub : (N.bin s (.atom s false none (some x)) M).SmallN := .bin .atom m
      rw [N.map] at trc
      cases s
      · obtain ⟨_,_,z,t,r,p⟩ := trc
        rw [N.map_map,Option.map_comp_map,← extend_inst] at p
        exact ih (extend_ready (shift_ready a t.toKeep) r) sub (carried a t.toKeep sm h z) p
      obtain ⟨z,b⟩ := h
      have r := extend_ready a (down (a x) b.1)
      rw [Trace] at trc
      obtain ⟨_,_,t,p⟩ := trc z (down (a x) b.1)
      rw [← extend_inst,N.map_map] at p
      exact ih (shift_ready r t.toKeep) sub (carried r t.toKeep sub b) p

theorem exclude_inst {P : N (Option α)} (a : Ready w σ) (sm : P.SmallN)
    (h : ∃ z, Avail w z ∧ N.Holds rel (extend σ z) P) :
    ¬Trace body o ρ L k w ((N.quant true P).map σ) := by
  obtain ⟨z,m,p⟩ := h
  cases k with
  | zero => simp [Trace]
  | succ k =>
    rw [N.map,Trace]
    intro trc
    obtain ⟨_,_,t,d⟩ := trc z m
    rw [← extend_inst,N.map_map] at d
    have r := extend_ready a m
    exact exclude (shift_ready r t.toKeep) sm (carried r t.toKeep sm p) d

abbrev Sat (σ : ℕ → Obj) (p : Formula) := p.Real rel (fun _ => True) σ (fun _ _ => False)

variable {p : Formula} {τ : ℕ → Obj} {j : ℕ}

theorem plain (a : Ready w τ) (m : Matrix true p) (h : Sat τ p) :
    ¬Trace body o ρ L k w (tr τ true p) := by
  have e : (tr id true p).map τ = tr τ true p := by rw [tr_map,comp_id]
  rw [← e]
  apply exclude a (tr_small m _ _)
  rw [tr_small_real m,comp_id]; exact h

theorem exists_plain (a : Ready w τ) (m : Matrix true p)
    (h : ∃ z, Avail w z ∧ Sat (update τ j z) p) :
    ¬Trace body o ρ L k w (tr τ true (.ex j p)) := by
  have e : (tr id true (.ex j p)).map τ = tr τ true (.ex j p) := by rw [tr_map,comp_id]
  rw [← e,tr]
  apply exclude_inst a (tr_small m _ _)
  obtain ⟨z,r,s⟩ := h
  refine ⟨z,r,?_⟩
  rw [tr_small_real m,extend_lift,comp_id]; exact s

theorem trace_ext (a : Ready w τ) : ¬Trace body o ρ L k w (tr τ true Small.extension.form) := by
  apply plain a Small.extension.mat
  rw [Sat,Small.spec]; exact fun h => R5KFairFamilies.extensional h

theorem trace_pair (a : Ready w τ) : ¬Trace body o ρ L k w (tr τ true (.ex 2 Small.pairing.form)) := by
  apply exists_plain a Small.pairing.mat
  obtain ⟨z,r,h⟩ := pairing (a 0) (a 1)
  exact ⟨z,r,by simpa [Sat,Small.spec] using h⟩

theorem trace_union (a : Ready w τ) : ¬Trace body o ρ L k w (tr τ true (.ex 1 Small.union.form)) := by
  apply exists_plain a Small.union.mat
  obtain ⟨z,r,h⟩ := unionSet (a 0)
  refine ⟨z,r,?_⟩
  simp only [Sat,Small.spec,update_self,update_of_ne (by decide : (0 : ℕ) ≠ 1)]
  exact h

end R5KFairFamilies
