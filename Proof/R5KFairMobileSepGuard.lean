import R5KFairMobileSepClass
set_option autoImplicit false
noncomputable section
namespace R5KFairMobileSep
open Function R5KFairCompile R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded

open R5KFairMobile
open R5KFairOrdinal (Slim dec)

inductive GuardOf (j : ℕ) : Formula → Prop where
  | neg {p} : GuardOf j p → GuardOf j p.neg
  | left {p q} : GuardOf j p → GuardOf j (.and p q)
  | right {p q} : GuardOf j q → GuardOf j (.and p q)
  | guard {i p} : i ≠ j → GuardOf j (bounded i j p)
  | inner {i k p} : i ≠ j → GuardOf j p → GuardOf j (bounded i k p)

theorem GuardOf.free {j : ℕ} {p : Formula} (h : GuardOf j p) : p.free false j := by
  induction h with
  | neg _ ih => exact ih
  | left _ ih => exact .inl ih
  | right _ ih => exact .inr ih
  | guard e => exact ⟨fun _ => e.symm,.inl ⟨rfl,.inr rfl⟩⟩
  | inner e _ ih => exact ⟨fun _ => e.symm,.inr ih⟩

def mix (σ : ℕ → U) (τ : ℕ → ℕ) (i : ℕ) : U :=
  match σ i with
  | .inl _ => R5KFairMobile.base (τ i)
  | .inr j => extra j

def proj (σ : ℕ → U) (i : ℕ) : ℕ := Sum.elim id id (σ i)

theorem reset (σ : ℕ → U) (i x : ℕ) :
    mix (update σ i (R5KFairMobile.base 0)) (update (proj σ) i x) = update σ i (R5KFairMobile.base x) := by
  funext j; by_cases e : j = i
  · subst j; simp [mix,R5KFairMobile.base]
  simp only [mix,proj,update_of_ne e]; cases σ j <;> rfl

def bit (b : Prop) := @ite Formula b (Classical.propDecidable _) (.eq 0 0) (.neg (.eq 0 0))
theorem bit_mat (b : Prop) : Matrix true (bit b) := by
  unfold bit; split; exact .eq _ _; exact .neg (.eq _ _)

theorem bit_real (b : Prop) (τ) : R5KFairOrdinal.Real τ (bit b) ↔ b := by
  unfold bit; split <;> simp_all [R5KFairOrdinal.Real,Formula.Real]

theorem translate {σ : ℕ → U} {p : Formula} (m : Matrix true p)
    (safe : ∀ j, GuardOf j p → Basic (σ j)) :
    ∃ q, Matrix true q ∧ ∀ τ, Real (mix σ τ) p ↔ R5KFairOrdinal.Real τ q := by
  induction m generalizing σ with
  | eq i j =>
    rcases a : σ i with x|x <;> rcases b : σ j with y|y
    · refine ⟨_,.eq i j,fun τ => ?_⟩
      simp [Real,R5KFairOrdinal.Real,Formula.Real,mix,a,b,R5KFairMobile.base]
    · exact ⟨_,bit_mat False,fun τ => by rw [bit_real]; simp [Real,Formula.Real,mix,a,b,R5KFairMobile.base,extra]⟩
    · exact ⟨_,bit_mat False,fun τ => by rw [bit_real]; simp [Real,Formula.Real,mix,a,b,R5KFairMobile.base,extra]⟩
    exact ⟨_,bit_mat (x = y),fun τ => by rw [bit_real]; simp [Real,Formula.Real,mix,a,b,extra]⟩
  | mem i j =>
    rcases a : σ i with x|x <;> rcases b : σ j with y|y
    · exact ⟨_,.mem i j,fun τ => by simp only [Real,bel,Formula.Real,mix,a,b]; rfl⟩
    · exact ⟨_,bit_mat True,fun τ => by rw [bit_real]; simp only [Real,bel,Formula.Real,mix,a,b]; rfl⟩
    · exact ⟨_,bit_mat False,fun τ => by rw [bit_real]; simp only [Real,bel,Formula.Real,mix,a,b]; rfl⟩
    exact ⟨_,bit_mat (Mem V (extra x) (extra y)),fun τ => by rw [bit_real]; simp only [Real,bel,Formula.Real,mix,a,b]; rfl⟩
  | neg _ ih =>
    obtain ⟨q,m,t⟩ := ih (fun j h => safe j (.neg h))
    exact ⟨_,.neg m,fun τ => not_congr (t τ)⟩
  | both _ _ ih jh =>
    obtain ⟨q,m,t⟩ := ih (fun j h => safe j (.left h))
    obtain ⟨r,n,u⟩ := jh (fun j h => safe j (.right h))
    exact ⟨_,.both m n,fun τ => and_congr (t τ) (u τ)⟩
  | exists' _ e => cases e
  | @bd q i j ne _ ih =>
    obtain ⟨b,d⟩ := safe j (.guard ne)
    obtain ⟨r,n,t⟩ := ih (σ := update σ i (R5KFairMobile.base 0)) (by
      intro k h; by_cases e : k = i
      · subst k; rw [update_self]; exact ⟨_,rfl⟩
      rw [update_of_ne e]; exact safe k (.inner (Ne.symm e) h))
    refine ⟨_,.bd _ _ ne n,fun τ => ?_⟩
    have f (x : ℕ) : mix (update σ i (R5KFairMobile.base 0)) (update τ i x) = update (mix σ τ) i (R5KFairMobile.base x) := by
      funext k; by_cases e : k = i
      · subst k; simp [mix,R5KFairMobile.base]
      simp only [mix,update_of_ne e]
    have g (x) := t (update τ i x)
    simp only [f] at g
    have u : mix σ τ j = R5KFairMobile.base (τ j) := by rw [mix,d]
    simp only [Real,R5KFairOrdinal.Real,bounded,bel,Formula.Real,update_self,update_of_ne ne.symm,u]
    constructor
    · rintro ⟨x|x,h,v⟩
      · exact ⟨_,h,(g x).mp v⟩
      exact h.elim
    rintro ⟨x,h,v⟩; exact ⟨R5KFairMobile.base x,h,(g x).mpr v⟩

variable {σ : ℕ → U} {p : Formula}

def Safe (σ : ℕ → U) (p : Formula) := ∀ j, j ≠ 0 → GuardOf j p → Basic (σ j)

theorem safe_def (m : Matrix true p) (s : Safe σ p) : Definable (sectionB (selected σ p)) := by
  obtain ⟨q,n,u⟩ := translate (σ := update σ 0 (base 0)) m (by
    intro j h; by_cases e : j = 0
    · subst j; rw [update_self]; exact ⟨_,rfl⟩
    rw [update_of_ne e]; exact s _ e h)
  have r (i) := u (update (proj σ) 0 i)
  simp only [reset] at r
  cases h : σ 1 with
  | inl a =>
    refine ⟨_,proj σ,.both (.mem 0 1) n,fun i => and_congr ?_ (r i)⟩
    change Mem V (base i) (σ 1) ↔ R5KFairOrdinal.Real (update (proj σ) 0 i) (bel 0 1)
    simp (disch := decide) only [R5KFairOrdinal.Real,bel,Formula.Real,update_self,update_of_ne,proj,h]
    rfl
  | inr a =>
    refine ⟨_,proj σ,n,fun i => ?_⟩
    change Mem V (base i) (σ 1) ∧ _ ↔ _
    rw [h,and_iff_right (show Mem V (base i) (extra a) from trivial)]; exact r i

theorem basic_safe (m : Matrix true p) (a : Basic (σ 1)) (s : Safe σ p) : ¬Missing σ p := by
  obtain ⟨i,h⟩ := a
  have d := safe_def m s
  have b : Slim (dec '' sectionB (selected σ p)) := by
    apply (R5KFairOrdinal.cover_iff _).mp
    exact ⟨i,fun _ e => by have l := e.1; rw [h] at l; exact l⟩
  intro miss
  rcases exact_split.mp miss with ⟨j,_,t,_⟩|⟨_,_,t⟩|⟨_,_,t⟩
  · have l := t.1; rw [h] at l; exact l.elim
  · exact t b
  exact t d

theorem code_finite {B : Set ℕ} (h : B.Finite) : ∃ z, ∀ i, Mem R5KFairOrdinal.V i z ↔ i ∈ B := by
  induction B,h using Set.Finite.induction_on with
  | empty => exact ⟨_,fun i => iff_of_false (R5KFairOrdinal.empty i) id⟩
  | @insert i B _ _ ih =>
    obtain ⟨z,t⟩ := ih
    obtain ⟨p,d⟩ := R5KFairOrdinal.pair i i
    obtain ⟨a,r⟩ := R5KFairOrdinal.combine p z
    refine ⟨a,fun j => ?_⟩; rw [r,d,or_self,t,Set.mem_insert_iff]

theorem infinite_base (miss : Missing σ p) (b : ∀ i, ¬selected σ p (extra i)) :
    (sectionB (selected σ p)).Infinite := by
  intro h
  obtain ⟨z,t⟩ := code_finite h
  obtain ⟨i|i,k⟩ := miss (base z)
  · exact k (t i)
  exact k (iff_of_false id (b i))

theorem necessary (m : Matrix true p) (fr : ¬p.free false 2) (miss : Missing σ p) :
    (¬Basic (σ 1) ∧ (Hole (selected σ p) ∨ Wide (selected σ p))) ∨
    (Complex (selected σ p) ∧ ∃ j, j ≠ 0 ∧ j ≠ 2 ∧ GuardOf j p ∧ ¬Basic (σ j)) := by
  rcases exact_split.mp miss with h|h|h
  · left; refine ⟨?_,.inl h⟩
    obtain ⟨_,_,r,_⟩ := h
    rintro ⟨i,t⟩; have u := r.1; rw [t] at u; exact u.elim
  · left; refine ⟨?_,.inr h⟩
    rintro ⟨i,t⟩; apply h.2.2; apply (R5KFairOrdinal.cover_iff _).mp
    exact ⟨i,fun _ e => by have l := e.1; rw [t] at l; exact l⟩
  right; refine ⟨h,?_⟩
  by_contra! a; apply h.2.2; apply safe_def m
  intro j u v; exact a j u (fun e => fr (e ▸ v.free)) v
end R5KFairMobileSep
