import R4LogicTransfer

/-! Finite one-sided syntax. A binder adds `none` to the parameter type,
keeping every old leaf under `some`, even if slots 0 or 1 are rebound. -/
namespace R5KLogic
open OneY.PairPTO.ACA.Second Formula Function

/-- `true` selects a positive atom, conjunction, or existential. -/
inductive N : Type → Type 1 where
  | atom {α : Type} (pos eq : Bool) (x y : α) : N α
  | bin {α : Type} (conj : Bool) (p q : N α) : N α
  | quant {α : Type} (ex : Bool) (p : N (Option α)) : N α

variable {α β γ : Type}
namespace N

noncomputable def dual : {α : Type} → N α → N α
  | _, .atom b e x y => .atom (!b) e x y
  | _, .bin b p q => .bin (!b) p.dual q.dual
  | _, .quant b p => .quant (!b) p.dual

noncomputable def map : {α β : Type} → (α → β) → N α → N β
  | _, _, f, .atom b e x y => .atom b e (f x) (f y)
  | _, _, f, .bin b p q => .bin b (map f p) (map f q)
  | _, _, f, .quant b p => .quant b (map (Option.map f) p)

noncomputable def depth : {α : Type} → N α → ℕ
  | _, .atom .. => 0
  | _, .bin _ p q => max p.depth q.depth + 1
  | _, .quant _ p => p.depth + 1

noncomputable def inst (p : N (Option α)) (a : α) := p.map (fun i => i.getD a)

@[simp] theorem dual_dual (p : N α) : p.dual.dual = p := by
  induction p <;> simp_all [dual]

@[simp] theorem depth_dual (p : N α) : p.dual.depth = p.depth := by
  induction p <;> simp_all [dual, depth]

@[simp] theorem map_dual (f : α → β) (p : N α) : p.dual.map f = (p.map f).dual := by
  induction p generalizing β <;> simp_all [dual, map]

@[simp] theorem depth_map (f : α → β) (p : N α) : (p.map f).depth = p.depth := by
  induction p generalizing β <;> simp_all [map, depth]

@[simp] theorem map_map (g : β → γ) (f : α → β) (p : N α) :
    (p.map f).map g = p.map (g ∘ f) := by
  induction p generalizing β γ with
  | quant b p ih => simp only [map,ih,Option.map_comp_map]
  | _ => simp_all [map]
end N

def lift (σ : ℕ → α) (x : ℕ) := update (some ∘ σ) x none

noncomputable def tr : {α : Type} → (ℕ → α) → Bool → Formula → N α
  | _, σ, s, .eq x y => .atom s true (σ x) (σ y)
  | _, σ, s, .rel _ x y => .atom s false (σ x) (σ y)
  | _, σ, s, .mem x _ => .atom s true (σ x) (σ x)
  | _, σ, s, .neg p => tr σ (!s) p
  | _, σ, s, .and p q => .bin s (tr σ s p) (tr σ s q)
  | _, σ, s, .ex x p => .quant s (tr (lift σ x) s p)
  | _, σ, s, .exSet _ p => tr σ s p

@[simp] theorem tr_dual (σ : ℕ → α) (s : Bool) (p : Formula) :
    (tr σ s p).dual = tr σ (!s) p := by
  induction p generalizing α s <;> simp_all only [tr,N.dual,Bool.not_not]

theorem tr_ren {σ : ℕ → α} {τ : ℕ → α} {p q : Formula} {f g : ℕ → ℕ}
    (r : Ren f g p q) (s : Bool) (h : ∀ i, p.free false i → σ i = τ (f i)) :
    tr σ s p = tr τ s q := by
  induction r generalizing α s with
  | eq | rel => rw [tr,tr,h _ ⟨rfl,.inl rfl⟩,h _ ⟨rfl,.inr rfl⟩]
  | mem => rw [tr,tr,h _ rfl]
  | neg _ ih => exact ih _ h
  | and _ _ ih jh => exact congrArg₂ (N.bin s) (ih _ fun i t => h _ (.inl t)) (jh _ fun i t => h _ (.inr t))
  | @ex f g p q x y fresh _ ih =>
    refine congrArg (N.quant s) (ih _ ?_)
    intro i hi
    by_cases e : i = x
    · subst i; simp [lift]
    simp only [lift,update_of_ne e,update_of_ne (fresh _ hi e),comp_apply,h _ ⟨fun _ => e,hi⟩]
  | exSet _ _ ih => exact ih _ (fun i t => h _ ⟨by simp,t⟩)

theorem tr_congr {σ τ : ℕ → α} {p : Formula} (s : Bool)
    (h : ∀ i, p.free false i → σ i = τ i) : tr σ s p = tr τ s p :=
  tr_ren (Ren.identity p) s h

theorem tr_map (f : α → β) (σ : ℕ → α) (s : Bool) (p : Formula) :
    (tr σ s p).map f = tr (f ∘ σ) s p := by
  induction p generalizing α β s with
  | ex x p ih =>
    rw [tr,tr,N.map,ih]
    congr 2
    funext i
    by_cases e : i = x <;> simp [lift,e]
  | _ => simp_all only [tr,N.map,comp_apply]

@[simp] theorem tr_inst (σ : ℕ → α) (s : Bool) (p : Formula) (x : ℕ) (a : α) :
    (tr (lift σ x) s p).inst a = tr (update σ x a) s p := by
  rw [N.inst,tr_map]
  congr 1
  funext i
  by_cases e : i = x <;> simp [lift,e]

theorem tr_sub {p q : Formula} {x y : ℕ} (σ : ℕ → α) (s : Bool)
    (r : Ren (update id x y) id p q) : tr (update σ x (σ y)) s p = tr σ s q := by
  apply tr_ren r
  intro i _
  by_cases e : i = x <;> simp [e]

end R5KLogic
