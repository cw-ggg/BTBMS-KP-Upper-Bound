import R5KFairMobileExit
set_option autoImplicit false
noncomputable section
namespace R5KFairMobile
open Function R5KFairCompile R5KLogic R5KLowerGap Point
open R5KLowerRestart.FairRun (X)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded

variable {p : Formula} {σ : ℕ → U}

theorem union_extra (i : ℕ) : ∃ j, ∀ x, Mem V x (extra j) ↔
    ∃ t, Mem V t (extra i) ∧ Mem V x t := by
  have h : ∃ j, ∀ a, value a < value j ↔ ∃ b, value b < value i ∧ value a < value b := by
    by_cases s : ∃ j, value j < value i ∧ ∀ k, value k < value i → value k ≤ value j
    · obtain ⟨j,t,e⟩ := s
      exact ⟨j,fun _ => ⟨fun a => ⟨j,t,a⟩,fun ⟨b,bh,h⟩ => h.trans_le (e b bh)⟩⟩
    refine ⟨i,fun a => ⟨fun l => ?_,fun ⟨_,e,t⟩ => t.trans e⟩⟩
    by_contra! u
    exact s ⟨a,l,u⟩
  obtain ⟨j,e⟩ := h
  refine ⟨j,?_⟩
  rintro (a|a)
  · obtain ⟨z,r⟩ := R5KFairOrdinal.pair a a
    exact iff_of_true trivial ⟨base z,trivial,(r a).mpr (.inl rfl)⟩
  rw [extra_lt,e]
  constructor
  · rintro ⟨b,g,l⟩
    exact ⟨extra b,(extra_lt ..).mpr g,(extra_lt ..).mpr l⟩
  rintro ⟨b|b,g,l⟩
  · exact l.elim
  exact ⟨b,(extra_lt ..).mp g,(extra_lt ..).mp l⟩

theorem union_set (x : U) : ∃ z, ∀ y, Mem V y z ↔ ∃ t, Mem V t x ∧ Mem V y t := by
  rcases x with a|a
  · obtain ⟨z,e⟩ := R5KFairOrdinal.union_set a
    refine ⟨base z,fun y => ⟨?_,?_⟩⟩
    · cases y with
      | inl y => intro h; obtain ⟨b,j,k⟩ := (e y).mp h; exact ⟨base b,j,k⟩
      | inr => exact False.elim
    rintro ⟨b|b,j,k⟩
    · rcases y with y|y; exact (e y).mpr ⟨b,j,k⟩; exact k.elim
    exact j.elim
  obtain ⟨j,e⟩ := union_extra a
  exact ⟨extra j,e⟩

theorem extra_not_double (n : ℕ) (x y : U) : ¬Graph.Double V (extra n) x y := by
  intro d
  let r := Sum.elim (id : ℕ → ℕ) (id : ℕ → ℕ)
  obtain ⟨i,m⟩ := Infinite.exists_notMem_finset ({r x,r y} : Finset ℕ)
  apply m; simp only [Finset.mem_insert,Finset.mem_singleton]
  exact ((d (base i)).mp trivial).imp (congrArg r) (congrArg r)

def Basic (x : U) := ∃ i, x = base i

theorem pair_iff : Real σ (.ex 2 Small.pairing.form) ↔ Basic (σ 0) ∧ Basic (σ 1) := by
  simp (disch := decide) only [Real,Formula.Real,Small.spec,update_self,update_of_ne]
  constructor
  · rintro ⟨z|z,d⟩
    · have below (t : U) (m : Mem V t (base z)) : Basic t := by
        rcases t with t|t; exact ⟨t,rfl⟩; exact m.elim
      exact ⟨below _ ((d _).mpr (.inl rfl)),below _ ((d _).mpr (.inr rfl))⟩
    exact (extra_not_double _ _ _ d).elim
  rintro ⟨⟨i,a⟩,⟨j,b⟩⟩; rw [a,b]
  obtain ⟨z,r⟩ := R5KFairOrdinal.pair i j
  refine ⟨base z,?_⟩
  rintro (k|k)
  · simpa only [base,Sum.inl.injEq] using (show Mem V (base k) (base z) ↔ k = i ∨ k = j from r k)
  exact iff_of_false id (by simp [base])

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
  | pair : (¬Basic (σ 0) ∨ ¬Basic (σ 1)) → Failure σ (.ex 2 Small.pairing.form)
  | sep (p : Formula) : Matrix true p → ¬p.free false 2 → Missing σ p →
      Failure σ (.ex 2 (Source.sep p))

theorem Failure.extraParam (h : Failure σ p) : ∃ j, ¬Basic (σ j) := by
  cases h with
  | pair bad => rcases bad with b|b; exact ⟨0,b⟩; exact ⟨1,b⟩
  | sep q m f bad =>
    by_contra! e
    unfold Basic at e
    choose τ t using e
    have eq : σ = base ∘ τ := funext t
    obtain ⟨z,r⟩ := R5KFairOrdinal.separate m f τ
    apply (sep_iff f).mpr bad
    refine ⟨base z,?_⟩
    rw [eq,← comp_update]; exact (absolute (Source.sep_small m) _).mpr r

theorem Failure.falseAt (h : Failure σ p) : ¬Real σ p := by
  cases h with
  | pair bad => exact fun e => (not_and_or.mpr bad) (pair_iff.mp e)
  | sep _ _ f bad => exact (sep_iff f).mpr bad

variable {o : OrderD} {ρ : Valuation} {w : World} {L k : ℕ} {τ : ℕ → Obj}

theorem classify (src : Source.Base p) (l : Lose o ρ w) (pay : Pay w (bank L k))
    (d : size p ≤ L) (b : size p < k) (c : 14 ≤ k) (a : ∀ i, Avail w (τ i))
    (n : No body o ρ w (tr τ true p)) :
    ∃ σ, Link k w (tr id true p).params σ τ ∧ Failure σ p := by
  obtain ⟨σ,j⟩ := link w (tr id true p).params τ a k
  have no : ¬Real σ p := by
    intro h
    have t : N.Holds V σ (tr id true p) := by
      rw [tr_real (R5KFairRegular.matrix src) _ _ (fun _ _ => False),comp_id]; exact h
    apply closed a j t l pay d b
    rw [tr_map,comp_id]; exact n
  refine ⟨σ,j,?_⟩
  cases src with
  | ext => exact (no ((Small.spec Small.extension).mpr fun g => ext g)).elim
  | pair => exact .pair (not_and_or.mp (mt pair_iff.mpr no))
  | union =>
    obtain ⟨u,r⟩ := union_set (σ 0)
    exact (no ⟨u,by simpa [Small.spec] using r⟩).elim
  | separate m f => exact .sep _ m f ((sep_iff f).mp no)
  | induction m f =>
    apply (no _).elim
    rw [Real,Schema.foundation_real m f]; exact fun step x => wf.induction x step
  | collect _ fr =>
    exact (collect body_low body_full l (pay.lower (by unfold bank; omega)) d fr a n).elim
end R5KFairMobile
