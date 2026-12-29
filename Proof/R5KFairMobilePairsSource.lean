import R5KFairMobilePairsExit
set_option autoImplicit false
noncomputable section
namespace R5KFairMobilePairs
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobile Point
open R5KLowerRestart.FairRun (X)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded

variable {p : Formula} {σ : ℕ → U}

def Missing (σ : ℕ → U) (p : Formula) := ∀ z, ∃ x,
    ¬ (Mem V x z ↔ Mem V x (σ 1) ∧ Real (update σ 0 x) p)

theorem sep_iff (f : ¬p.free false 2) : ¬Real σ (.ex 2 (Source.sep p)) ↔ Missing σ p := by
  rw [show Missing σ p = (¬∃ z, ∀ x, Mem V x z ↔ Mem V x (σ 1) ∧ Real (update σ 0 x) p) by
    unfold Missing; push Not; rfl]
  apply not_congr
  simp (disch := decide) only [Real,Source.sep,Formula.Real,every_real,Formula.real_imp,
    bel,update_self,update_of_ne,update_comm (show (2 : ℕ) ≠ 0 by decide),Formula.real_update f]
  apply exists_congr; intro z
  exact ⟨fun h x => ⟨h.1 x,fun a => h.2 x a.1 a.2⟩,fun h => ⟨fun x => (h x).mp,fun x b t => (h x).mpr ⟨b,t⟩⟩⟩

inductive Failure (σ : ℕ → U) : Formula → Prop where
  | sep (p : Formula) : Matrix true p → ¬p.free false 2 → Missing σ p →
      Failure σ (.ex 2 (Source.sep p))

theorem Failure.falseAt (h : Failure σ p) : ¬Real σ p := by
  cases h with | sep _ _ f bad => exact (sep_iff f).mpr bad

theorem basic_sep {q : Formula} (m : Matrix true q) (f : ¬q.free false 2)
    (b : ∀ i, Basic (σ i)) : Real σ (.ex 2 (Source.sep q)) := by
  unfold Basic at b
  choose τ t using b
  have eq : σ = base ∘ τ := funext t
  obtain ⟨z,r⟩ := R5KFairOrdinal.separate m f τ
  refine ⟨base z,?_⟩
  rw [eq,← comp_update]; exact (absolute (Source.sep_small m) _).mpr r

variable {o : OrderD} {ρ : Valuation} {w : World} {L k : ℕ} {τ : ℕ → Obj}

theorem classify (src : Source.Base p) (l : Lose o ρ w) (pay : Pay w (bank L k))
    (d : size p ≤ L) (b : size p < k) (c : 14 ≤ k) (a : ∀ i, Avail w (τ i))
    (n : No body o ρ w (tr τ true p)) :
    ∃ σ, Link k w (tr id true p).params σ τ ∧ Failure σ p := by
  have bad : ∃ σ, Link k w (tr id true p).params σ τ ∧ ¬Real σ p := by
    by_contra! yes
    apply no_neg p a _ l pay d b n
    intro σ j
    rw [tr_real (R5KFairRegular.matrix src) _ _ (fun _ _ => False),comp_id]
    exact yes σ j
  obtain ⟨σ,j,no⟩ := bad
  refine ⟨σ,j,?_⟩
  cases src with
  | ext => exact (no ((Small.spec Small.extension).mpr fun g => ext g)).elim
  | pair =>
    apply (no _).elim
    simpa (disch := decide) only [Real,Formula.Real,Small.spec,update_self,update_of_ne] using pair (σ 0) (σ 1)
  | union =>
    obtain ⟨u,r⟩ := union_set (σ 0)
    exact (no ⟨u,by simpa [Small.spec] using r⟩).elim
  | separate m f => exact .sep _ m f ((sep_iff f).mp no)
  | induction m f =>
    apply (no _).elim
    rw [Real,Schema.foundation_real m f]; exact fun step x => wf.induction x step
  | collect _ fr =>
    exact (collect body_low body_full l (pay.lower (by unfold bank; omega)) d fr a n).elim
end R5KFairMobilePairs
