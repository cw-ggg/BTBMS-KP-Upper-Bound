import R5KZeroSum

/-! Interpret a free arity in the first-order plan language. Index zero
is reserved for the arity and indices one and two for pairing witnesses. -/
set_option autoImplicit false
namespace R5KZero
open OneY.PairPTO.ACA Function Fml Raw
variable {N : Type} {W : ℕ → N → N → Prop} {P : N → Prop}

inductive Symbol
  | fixed (i : ℕ)
  | first (i : ℕ)
  | both (i : ℕ)
  | param

def interpret (R : Raw W) (k : N) : Symbol → N → N → Prop
  | .fixed i => W i
  | .first i => fun x => W i (R.pair k x)
  | .both i => fun x y => W i (R.pair k x) (R.pair k y)
  | .param => fun _ y => k = y

def paired (i j : ℕ) : Fml := .and (.rel fstIndex j 0) (.rel sndIndex j (i+3))

def atom (x y : ℕ) : Symbol → Fml
  | .fixed i => .rel i (x+3) (y+3)
  | .first i => .ex 1 (.and (paired x 1) (.rel i 1 (y+3)))
  | .both i => .ex 1 (.ex 2 (.and (paired x 1) (.and (paired y 2) (.rel i 1 2))))
  | .param => .eq 0 (y+3)

noncomputable def expand (σ : ℕ → Symbol) : Fml → Fml
  | .eq x y => .eq (x+3) (y+3)
  | .pred x => .pred (x+3)
  | .rel i x y => atom x y (σ i)
  | .neg p => .neg (expand σ p)
  | .and p q => .and (expand σ p) (expand σ q)
  | .ex x p => .ex (x+3) (expand σ p)

theorem pure (σ : ℕ → Symbol) {p : Fml} (h : p.Pure) : (expand σ p).Pure := by
  induction p with
  | rel i x y => rw [expand];cases σ i <;> simp [atom,paired,Fml.Pure]
  | _ => simp_all [expand,Fml.Pure]

theorem paired_iff (R : Raw W) (ρ : ℕ → N) (i j : ℕ) :
    (paired i j).Real W P ρ ↔ ρ j = R.pair (ρ 0) (ρ (i+3)) := by
  rw [paired,Real,Real,Real,R.fst_graph,R.snd_graph]
  constructor
  · rintro ⟨u,v⟩;rw [u,v,R.pair_unpair]
  · intro e;rw [e,R.left_pair,R.right_pair];exact ⟨rfl,rfl⟩

theorem atom_iff (R : Raw W) (ρ : ℕ → N) (x y : ℕ) (s : Symbol) :
    (atom x y s).Real W P ρ ↔ interpret R (ρ 0) s (ρ (x+3)) (ρ (y+3)) := by
  cases s with
  | fixed | param => rfl
  | first | both =>
    simp (disch := omega) only [atom,Real,paired_iff R,update_self,update_of_ne,interpret]
    simp

theorem expand_iff (R : Raw W) (σ : ℕ → Symbol) (p : Fml) (ρ : ℕ → N) :
    (expand σ p).Real W P ρ ↔ p.Real (interpret R (ρ 0) ∘ σ) P (fun i => ρ (i+3)) := by
  induction p generalizing ρ with
  | eq | pred => rfl
  | rel => exact atom_iff R _ _ _ _
  | neg _ ih => exact not_congr (ih _)
  | and _ _ ih jh => exact and_congr (ih _) (jh _)
  | ex x p ih =>
    rw [expand,Real,Real]
    refine exists_congr fun z => ?_
    have eq : (fun i => update ρ (x+3) z (i+3)) = update (fun i => ρ (i+3)) x z := by
      funext i
      simp [update_apply]
    rw [ih,eq,update_of_ne (show 0 ≠ x+3 by omega)]

theorem parameters (h : Transfer standard W P) (R : Raw W) (σ : ℕ → Symbol) (p : Fml)
    (hp : p.Pure) (a : ∀ k ρ, p.Real (interpret Raw.standardModel k ∘ σ) (fun _ => False) ρ)
    (k : N) : p.Real (interpret R k ∘ σ) P (fun _ => k) := by
  have b := h.truth _ (pure σ hp) (fun ρ => (expand_iff Raw.standardModel σ p ρ).mpr (a _ _))
  exact (expand_iff R σ p (fun _ => k)).mp (b _)

end R5KZero
