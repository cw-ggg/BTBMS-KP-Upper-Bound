import R5KLogicRoot

namespace R5KLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Formula Function R4Logic
variable {α β : Type} {p : Formula}

namespace N

noncomputable def params : {α : Type} → N α → List α
  | _, .atom _ _ x y => [x,y]
  | _, .bin _ p q => p.params ++ q.params
  | _, .quant _ p => p.params.filterMap id

@[simp] theorem params_dual (A : N α) : A.dual.params = A.params := by
  induction A <;> simp_all [params,dual]

@[simp] theorem mem_quant (b : Bool) (A : N (Option α)) (a : α) :
    a ∈ (quant b A).params ↔ some a ∈ A.params := by
  simp [params]

/-- Syntactic boundedness is recognized by the exact guarded pattern.
In particular the right argument must be an older parameter. -/
inductive SmallN : {α : Type} → N α → Prop where
  | atom {α : Type} {s r : Bool} {x y : α} : SmallN (atom s r x y)
  | bin {α : Type} {A B : N α} {s : Bool} : SmallN A → SmallN B → SmallN (bin s A B)
  | guard {α : Type} {s : Bool} {x : α} {P : N (Option α)} : SmallN P →
      SmallN (quant s (bin s (atom s false none (some x)) P))

theorem SmallN.dual {A : N α} (h : A.SmallN) : A.dual.SmallN := by
  induction h with
  | atom => exact .atom
  | bin _ _ ih jh => exact .bin ih jh
  | guard _ ih => exact .guard ih

theorem SmallN.map {A : N α} (h : A.SmallN) (f : α → β) : (A.map f).SmallN := by
  induction h generalizing β with
  | atom => exact .atom
  | bin _ _ ih jh => exact .bin (ih _) (jh _)
  | guard _ ih => exact .guard (ih _)
end N

theorem tr_small (m : Matrix true p) (σ : ℕ → α) (s : Bool) : (tr σ s p).SmallN := by
  induction m generalizing α s with
  | eq | mem => exact .atom
  | neg _ ih => exact ih _ _
  | both _ _ ih jh => exact .bin (ih _ _) (jh _ _)
  | exists' _ e _ _ => cases e
  | bd x y ne _ ih =>
    simp only [bounded,bel,tr,lift,update_self,update_of_ne ne.symm,comp_apply]
    exact .guard (ih _ s)

theorem support (σ : ℕ → α) (s : Bool) (p : Formula) (a : α) :
    a ∈ (tr σ s p).params ↔ ∃ i, p.free false i ∧ σ i = a := by
  induction p generalizing α s with
  | eq | rel | mem => simp [tr,free,N.params,or_and_right,exists_or,eq_comm]
  | and _ _ ih jh => simp only [tr,N.params,List.mem_append,free,ih,jh,or_and_right,exists_or]
  | neg _ ih => exact ih _ _ _
  | ex x p ih =>
    rw [tr,N.mem_quant,ih]
    apply exists_congr
    intro i
    by_cases e : i = x <;> simp [lift,e,free]
  | exSet _ _ ih => simp only [tr,free,ih]; simp

theorem goal_closed (Q : Declared.Order) : (goal Q).params = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a m
  obtain ⟨i,t,_⟩ := (support _ _ _ _).mp m
  exact sentence_closed Q false i t

theorem goal_form (Q : Declared.Order) :
    ∃ P : N (Option Bool), goal Q = .quant true P ∧ P.SmallN :=
  ⟨_,rfl,tr_small (bounded_matrix Q) (lift (seed false true) 0) true⟩

end R5KLogic
