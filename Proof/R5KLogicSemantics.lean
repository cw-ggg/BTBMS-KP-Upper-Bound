import R5KLogicRank

namespace R5KLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Formula Function R4Logic
variable {α β U : Type} {V : Relation U}

def extend (ρ : α → U) (u : U) : Option α → U := fun i => Option.elim i u ρ

def sign (s : Bool) (p : Prop) := if s then p else ¬p

namespace N

noncomputable def Holds (V : Relation U) : {α : Type} → (α → U) → N α → Prop
  | _,ρ,.atom s e x y => sign s (if e then ρ x = ρ y else Mem V (ρ x) (ρ y))
  | _,ρ,.bin b p q => if b then Holds V ρ p ∧ Holds V ρ q else Holds V ρ p ∨ Holds V ρ q
  | _,ρ,.quant b p => if b then ∃ u, Holds V (extend ρ u) p else ∀ u, Holds V (extend ρ u) p

@[simp] theorem holds_dual (ρ : α → U) (A : N α) :
    Holds V ρ A.dual ↔ ¬Holds V ρ A := by
  induction A with
  | atom s => cases s <;> simp [Holds,dual,sign]
  | bin b _ _ ih jh => cases b <;> simp only [Holds,dual,ih,jh] <;> simp; tauto
  | quant b _ ih => cases b <;> simp [Holds,dual,ih]

theorem holds_map (ρ : β → U) (f : α → β) (A : N α) :
    Holds V ρ (A.map f) ↔ Holds V (ρ ∘ f) A := by
  induction A generalizing β with
  | atom => rfl
  | bin b _ _ ih jh => cases b <;> simp [Holds,map,ih,jh]
  | quant b p ih =>
    have h (u : U) : extend ρ u ∘ Option.map f = extend (ρ ∘ f) u := by
      funext i; cases i <;> rfl
    cases b <;> simp [Holds,map,ih,h]

theorem holds_inst (ρ : α → U) (u : α) (P : N (Option α)) :
    Holds V ρ (P.inst u) ↔ Holds V (extend ρ (ρ u)) P := by
  rw [inst,holds_map]
  have e : ρ ∘ (fun i : Option α => i.getD u) = extend ρ (ρ u) := by
    funext i; cases i <;> rfl
  rw [e]
end N

theorem extend_lift (ρ : α → U) (σ : ℕ → α) (u : U) (x : ℕ) :
    extend ρ u ∘ lift σ x = update (ρ ∘ σ) x u := by
  funext i
  by_cases h : i = x <;> simp [extend,lift,h]

theorem tr_real {p : Formula} (m : Matrix false p) (ρ : α → U) (σ : ℕ → α)
    (ζ : ℕ → U → Prop) : N.Holds V ρ (tr σ true p) ↔
    p.Real V (fun _ => True) (ρ ∘ σ) ζ := by
  induction p generalizing α with
  | eq => rfl
  | rel r => cases m; rfl
  | mem | exSet => cases m
  | neg p ih =>
    cases m with
    | neg h =>
      rw [tr,← tr_dual σ true p]
      rw [N.holds_dual,ih h,Real]
  | and _ _ ih jh =>
    cases m with
    | both h k => exact and_congr (ih h _ _) (jh k _ _)
  | ex x p ih =>
    have t : Matrix false p := by
      cases m with
      | exists' _ _ k => exact k
      | bd _ _ _ k => exact .both (.mem _ _) k
    rw [tr,N.Holds,Real]
    refine exists_congr fun u => ?_
    rw [ih t,extend_lift]

theorem tr_small_real {p : Formula} (m : Matrix true p) (ρ : α → U) (σ : ℕ → α) :
    N.Holds V ρ (tr σ true p) ↔ p.Real V (fun _ => True) (ρ ∘ σ) (fun _ _ => False) :=
  tr_real (HeadBackground.weaken m) ρ σ _

/-- This witness predicate is precisely the one used by `R5KUpper.target`.
The equality is independent of both distinguished parameters. -/
theorem goal_witness (V : Relation U) (Q : Declared.Order) (ρ : Bool → U) :
    ∃ P : N (Option Bool), goal Q = .quant true P ∧ P.SmallN ∧
      (fun u => N.Holds V (extend ρ u) P) = R4Logic.root V Q := by
  refine ⟨tr (lift (seed false true) 0) true (matrix Q),rfl,tr_small (bounded_matrix Q) _ _,?_⟩
  funext u
  apply propext
  rw [tr_small_real (bounded_matrix Q),matrix_real,extend_lift,update_self]

theorem good_real {w c : α} (ρ : α → U) :
    N.Holds V ρ (tr (seed w c) true Small.good.form) ↔
    NumberSet V (ρ w) ∧ Head.Ord V (ρ c) ∧ ¬Index.Zero V (ρ c) := by
  rw [tr_small_real Small.good.mat,Small.spec]
  simp [seed]

theorem test_real {w c : α} (ρ : α → U) (a : α) :
    N.Holds V ρ (tr (update (seed w c) 2 a) false Small.surjection.form) ↔
    ¬Graph.Surj V (ρ a) (ρ w) (ρ c) := by
  rw [← show (tr (update (seed w c) 2 a) true Small.surjection.form).dual =
    tr (update (seed w c) 2 a) false Small.surjection.form from tr_dual _ true _,N.holds_dual,
    tr_small_real Small.surjection.mat,Small.spec]
  simp [seed]
end R5KLogic
