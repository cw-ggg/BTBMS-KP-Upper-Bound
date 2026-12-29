import R5KFairMobileTrace
set_option autoImplicit false
noncomputable section
namespace R5KFairMobile
open Function R5KFairCompile R5KLogic R5KLowerGap Point
open R5KLowerRestart.FairRun (X)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded

abbrev Real (σ : ℕ → U) (p : Formula) := p.Real V (fun _ => True) σ (fun _ _ => False)
abbrev base (i : ℕ) : U := .inl i
abbrev extra (i : ℕ) : U := .inr i
abbrev value (i : ℕ) := (blockEnum i).val

theorem extra_lt (i j : ℕ) : Mem V (extra i) (extra j) ↔ value i < value j := by
  change (⟨⟨[]⟩,i⟩ : Point) < ⟨⟨[]⟩,j⟩ ↔ _
  rw [Point.lt]; simp [Point.val]

theorem base_acc (i : ℕ) : Acc (Mem V) (base i) := by
  induction i using R5KFairOrdinal.wf.induction with
  | h i ih =>
    constructor
    rintro (j|j) e
    · exact ih j e
    exact e.elim

theorem wf : WellFounded (Mem V) := by
  constructor
  rintro (i|i)
  · exact base_acc i
  induction i using (Ordinal.lt_wf.onFun (f := value)).induction with
  | h i ih =>
    constructor
    rintro (j|j) e
    · exact base_acc j
    exact ih j ((extra_lt ..).mp e)

theorem ext {x y : U} (h : ∀ t, Mem V t x ↔ Mem V t y) : x = y := by
  rcases x with i|i <;> rcases y with j|j
  · exact congrArg base (R5KFairOrdinal.ext fun t => h (base t))
  · exact (wf.irrefl.irrefl (base i) ((h (base i)).mpr trivial)).elim
  · exact (wf.irrefl.irrefl (base j) ((h (base j)).mp trivial)).elim
  rcases lt_trichotomy (value i) (value j) with l|e|l
  · exact (wf.irrefl.irrefl (extra i) ((h (extra i)).mpr ((extra_lt ..).mpr l))).elim
  · exact congrArg extra (blockEnum.injective (Subtype.ext e))
  exact (wf.irrefl.irrefl (extra j) ((h (extra j)).mp ((extra_lt ..).mpr l))).elim

theorem absolute {p : Formula} (m : Matrix true p) (σ : ℕ → ℕ) :
    Real (base ∘ σ) p ↔ R5KFairOrdinal.Real σ p := by
  symm; apply Matrix.absolute m (⟨base,fun _ _ e => Sum.inl.inj e⟩ : ℕ ↪ U) (fun _ _ => Iff.rfl) _ (fun _ => rfl)
  rintro _ (i|i) e
  · exact ⟨i,rfl⟩
  exact e.elim

theorem good : NumberSet V (base 0) ∧ Head.Ord V (base 1) ∧ ¬Index.Zero V (base 1) := by
  have s := absolute Small.good.mat (seed 0 1)
  simp (disch := decide) only [Real,R5KFairOrdinal.Real,Small.spec,comp_apply,seed,update_self,update_of_ne] at s
  exact s.mpr R5KFairOrdinal.good

abbrev empty := base (R5KFairOrdinal.N 0)

theorem no_pair (x y : U) : ¬Graph.Pair V empty x y := by
  rintro ⟨s,_,_,_,h⟩
  have z := (h s).mpr (.inl rfl)
  cases s with
  | inl i => exact R5KFairOrdinal.empty i z
  | inr => exact z.elim

theorem test (x : U) : ¬Graph.Surj V x (base 0) (base 1) := by
  cases x with
  | inl i =>
    have s := absolute Small.surjection.mat (update (seed 0 1) 2 i)
    simp (disch := decide) only [Real,R5KFairOrdinal.Real,Small.spec,comp_apply,seed,update_self,update_of_ne] at s
    exact fun h => R5KFairOrdinal.no_test i (s.mp h)
  | inr =>
    intro h
    obtain ⟨_,_,_,p⟩ := h.1.1 empty trivial
    exact no_pair _ _ p

theorem not_number (i : ℕ) : ¬NumberSet V (extra i) := by
  intro h
  rcases h.2.2 (base 0) trivial with z|⟨x,_,s⟩
  · exact z _ (show Mem V (base (R5KFairOrdinal.N 0)) (base 0) from R5KFairOrdinal.N_mem 0)
  have m := (s x).mpr (.inr rfl)
  rcases x with j|j
  · obtain ⟨r,rfl⟩ := (R5KFairOrdinal.zero_iff j).mp m
    rcases (s (base (R5KFairOrdinal.N (r+1)))).mp (R5KFairOrdinal.N_mem (r+1)) with l|l
    · obtain ⟨a,u,e⟩ := (R5KFairOrdinal.n_iff _ _).mp l
      have := R5KFairOrdinal.N_inj e; omega
    have := R5KFairOrdinal.N_inj (Sum.inl.inj l); omega
  exact m.elim

theorem no_table {x y : U} (n : NumberSet V x) (a : table V x y) : False := by
  rcases x with i|i
  · rcases y with j|j
    · have b := absolute (Small.numberSet (by decide : 0 < 1)).mat (fun _ => i)
      have c := absolute (Small.small_table (by decide : 0 < 2) (by decide : 1 < 2)).mat (seed i j)
      simp (disch := decide) only [Real,R5KFairOrdinal.Real,Small.spec,comp_apply,seed,update_self,update_of_ne] at b c
      exact R5KFairOrdinal.no_table (b.mp n) (c.mp a)
    obtain ⟨_,_,_,_,_,_,_,_,p⟩ := a.1 empty trivial
    exact no_pair _ _ p
  exact not_number i n

theorem root (Q : Declared.Order) (z : U) : ¬R4Logic.root V Q z := by
  rintro ⟨_,_,_,_,_,_,_,_,n,a,_⟩; exact no_table n a
end R5KFairMobile
