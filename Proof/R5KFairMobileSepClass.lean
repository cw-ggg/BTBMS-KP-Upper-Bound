import R5KFairMobileBoundary
set_option autoImplicit false
noncomputable section
namespace R5KFairMobileSep
open Function R5KFairCompile R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded

open R5KFairMobile
open R5KFairOrdinal (Slim dec)

variable {σ : ℕ → U} {p : Formula} {P : U → Prop} {B : Set ℕ}

def Definable (B : Set ℕ) := ∃ q τ, Matrix true q ∧
  ∀ i, i ∈ B ↔ R5KFairOrdinal.Real (update τ 0 i) q

theorem bounded_cut (h : Definable B) (s : Slim (dec '' B)) :
    ∃ z, ∀ i, Mem R5KFairOrdinal.V i z ↔ i ∈ B := by
  obtain ⟨q,τ,m,r⟩ := h
  obtain ⟨a,d⟩ := (R5KFairOrdinal.cover_iff _).mpr s
  obtain ⟨c,e⟩ := R5KFairOrdinal.env (dec ∘ τ) (fun i => (R5KFairOrdinal.decode _).known) q.bound
  obtain ⟨x,h⟩ := (R5KFairOrdinal.decode a).known
  let z := R5KFairOrdinal.code (R5KFairOrdinal.all_fine (.cut q x c))
  refine ⟨z,fun i => ?_⟩
  change dec i ∈ dec z ↔ _
  rw [show dec z = _ from R5KFairOrdinal.dec_code (R5KFairOrdinal.all_fine (.cut q x c))]
  change dec i ∈ ZFSet.sep (fun z => R5KFairOrdinal.raw (update (R5KFairOrdinal.read c).2 0 z) q)
    (R5KFairOrdinal.val x) ↔ _
  rw [ZFSet.mem_sep,← R5KFairOrdinal.raw_iff m (update τ 0 i),← r]
  · rw [h]; exact and_iff_right_of_imp fun l => d i l
  intro j l; by_cases b : j = 0
  · subst j; simp
  rw [update_of_ne b,update_of_ne b]; exact (e _ (Formula.free_lt l)).symm

def sectionB (P : U → Prop) : Set ℕ := {i | P (base i)}
def selected (σ : ℕ → U) (p : Formula) (x : U) := Mem V x (σ 1) ∧ Real (update σ 0 x) p

def Hole (P : U → Prop) := ∃ i x, P (extra i) ∧ Mem V x (extra i) ∧ ¬P x

def Wide (P : U → Prop) := (∀ i, ¬P (extra i)) ∧ (∃ i, ¬P (base i)) ∧ ¬Slim (dec '' sectionB P)

def Complex (P : U → Prop) := (∀ i, ¬P (extra i)) ∧ Slim (dec '' sectionB P) ∧ ¬Definable (sectionB P)

def Split (P : U → Prop) := Hole P ∨ Wide P ∨ Complex P

theorem down_cut (no : ¬Hole P) (some : ∃ i, P (extra i)) (bound : ∃ j, ¬P (extra j)) :
    ∃ j, ∀ x, Mem V x (extra j) ↔ P x := by
  obtain ⟨a,u⟩ := some
  obtain ⟨j,h,e⟩ := (Ordinal.lt_wf.onFun (f := value)).has_min {i | ¬P (extra i)} bound
  refine ⟨j,?_⟩
  rintro (i|i)
  · exact iff_of_true trivial (by by_contra t; exact no ⟨a,base i,u,trivial,t⟩)
  change Mem V (extra i) (extra j) ↔ P (extra i)
  rw [extra_lt]
  constructor
  · intro l; by_contra t; exact e i t l
  intro t
  rcases lt_trichotomy (value i) (value j) with l|b|l
  · exact l
  · obtain rfl := blockEnum.injective (Subtype.ext b); exact (h t).elim
  exact (no ⟨i,_,t,(extra_lt ..).mpr l,h⟩).elim

theorem exact_split : Missing σ p ↔ Split (selected σ p) := by
  let P := selected σ p
  constructor
  · intro h
    by_cases a : Hole P
    · exact .inl a
    by_cases b : ∃ i, P (extra i)
    · have e : ∃ i, ¬P (extra i) := by
        cases u : σ 1 with
        | inl => exact ⟨0,fun v => by have t := v.1; rw [u] at t; exact t.elim⟩
        | inr i => exact ⟨i,fun v => wf.irrefl.irrefl _ (show Mem V (extra i) (extra i) by have t := v.1; rw [u] at t; exact t)⟩
      obtain ⟨j,t⟩ := down_cut a b e
      obtain ⟨x,d⟩ := h (extra j); exact (d (t x)).elim
    push Not at b
    by_cases d : Slim (dec '' sectionB P)
    · refine .inr (.inr ⟨b,d,?_⟩)
      intro c; obtain ⟨z,t⟩ := bounded_cut c d
      obtain ⟨x|x,k⟩ := h (base z)
      · exact k (t x)
      exact k (iff_of_false id (b x))
    refine .inr (.inl ⟨b,?_,d⟩)
    by_contra! e
    obtain ⟨x|x,t⟩ := h (extra (heights 0))
    · exact t (iff_of_true trivial (e x))
    apply t; apply iff_of_false _ (b x)
    change ¬Mem V (extra x) (extra (heights 0)); rw [extra_lt]; simp [value,R5KFairMobile.heights]
  intro s z; by_contra! h
  change ∀ x, Mem V x z ↔ P x at h
  rcases z with z|z
  · have n (i) (r : P (extra i)) : False := (h _).mpr r
    have d : Definable (sectionB P) := by
      refine ⟨bel 0 1,fun _ => z,.mem _ _,fun i => ?_⟩
      simp (disch := decide) only [R5KFairOrdinal.Real,bel,Formula.Real,update_self,update_of_ne]
      exact (h (base i)).symm
    have l : Slim (dec '' sectionB P) := (R5KFairOrdinal.cover_iff _).mp ⟨z,fun i r => (h _).mpr r⟩
    rcases s with ⟨i,x,u,_⟩|⟨_,_,a⟩|⟨_,_,a⟩
    · exact n i u
    · exact a l
    exact a d
  rcases s with ⟨i,x,u,m,t⟩|⟨_,⟨i,r⟩,_⟩|⟨_,l,_⟩
  · apply t; apply (h _).mp
    cases x with
    | inl => trivial
    | inr j => exact (extra_lt ..).mpr (((extra_lt ..).mp m).trans ((extra_lt ..).mp ((h _).mpr u)))
  · exact r ((h _).mp trivial)
  obtain ⟨i,f⟩ := (R5KFairOrdinal.cover_iff _).mpr l
  exact R5KFairOrdinal.wf.irrefl.irrefl _ (f i ((h _).mp trivial))
end R5KFairMobileSep
