import R5KFairRegularGuard
/-! Interpretation of the actual source schemes on the regular domain. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairRegular
open R5KFairCompile hiding member
open Function R5KLogic R5KLowerGap R5KFairFamilies
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KLowerRestart.FairRun (X graph)

variable {p q : Formula} {σ : ℕ → U}

theorem collect_mat (m : Matrix true p) : Matrix false (Schema.collect p) := by
  have h := HeadBackground.weaken m
  unfold Schema.collect Formula.imp Formula.all bounded
  repeat' first | exact h | exact Matrix.mem .. | apply Matrix.neg | apply Matrix.both |
    apply Matrix.exists' _ rfl

theorem matrix (s : Source.Base p) : Matrix false p := by
  cases s with
  | ext => exact HeadBackground.weaken Small.extension.mat
  | pair => exact .exists' _ rfl (HeadBackground.weaken Small.pairing.mat)
  | union => exact .exists' _ rfl (HeadBackground.weaken Small.union.mat)
  | separate m _ => exact .exists' _ rfl (HeadBackground.weaken (Source.sep_small m))
  | collect m _ => exact collect_mat m
  | induction m _ => exact foundation_mat m

def Caps (p : Formula) := ∀ τ : ℕ → U, ∃ z : U, ∀ x, Mem V x (τ 2) →
  ∃ y, Mem V y z ∧ Real (update (update τ 0 x) 1 y) p

theorem single_caps : Caps single := by
  intro τ
  obtain ⟨z,h⟩ := repr (single_image (columns (τ 2).val)) (by
    rintro _ ⟨x,m,rfl⟩
    constructor
    intro u b
    rw [one_mem] at b; subst u; exact (τ 2).property.inv m)
  refine ⟨z,fun x m => ?_⟩
  have k := (h _).mpr ⟨x.val,m,rfl⟩
  refine ⟨⟨_,z.property.inv k⟩,k,(absolute single_mat _).mpr ?_⟩
  rw [comp_update,comp_update,single_iff]
  exact one_mem _

theorem constant_caps {i : ℕ} (a : i ≠ 0) (b : i ≠ 1) : Caps (.eq 1 i) := by
  intro τ
  obtain ⟨z,r⟩ := pair (τ i) (τ i)
  exact ⟨z,fun _ _ => ⟨_,(r _).mpr (.inl rfl),by simp [Real,Formula.Real,a,b]⟩⟩

theorem copy_caps : Caps (.eq 1 0) := fun τ =>
  ⟨τ 2,fun _ m => ⟨_,m,by simp [Real,Formula.Real]⟩⟩

theorem member_caps : Caps (bel 0 1) := by
  intro τ
  obtain ⟨z,r⟩ := pair (τ 2) (τ 2)
  exact ⟨z,fun _ m => ⟨_,(r _).mpr (.inl rfl),by simp [Real,Formula.Real,bel]; exact m⟩⟩

def Gap (σ : ℕ → U) (p : Formula) := (∀ x, Mem V x (σ 2) → ∃ y,
    Real (update (update σ 0 x) 1 y) p) ∧
  ∀ z : U, ∃ x, Mem V x (σ 2) ∧ ∀ y, Mem V y z → ¬Real (update (update σ 0 x) 1 y) p

theorem gap_iff (m : Matrix true q) (f : ¬q.free false 3) :
    ¬Real σ (Schema.collect q) ↔ Gap σ q := by
  rw [Real,Schema.collect_real m f,Collected,Classical.not_imp]
  push Not
  rfl

theorem double_fails : Gap (fun _ => small) withOmega := by
  constructor
  · intro x _
    obtain ⟨z,h⟩ := pair x small
    refine ⟨z,(absolute double_mat _).mpr ?_⟩
    rw [comp_update,comp_update,double_iff]
    intro t
    refine ⟨fun m => ?_,?_⟩
    · exact ((h ⟨_,z.property.inv m⟩).mp m).imp (congrArg Subtype.val) (congrArg Subtype.val)
    rintro (rfl|rfl)
    · exact (h x).mpr (.inl rfl)
    exact (h small).mpr (.inr rfl)
  intro z
  obtain ⟨i,r⟩ := double_gap z.val
  refine ⟨⟨_,acc_num i⟩,(omega_iff _).mpr ⟨i,rfl⟩,fun y m e => r ⟨y.val,m,?_⟩⟩
  have t := (absolute double_mat _).mp e
  rwa [comp_update,comp_update,double_iff] at t

theorem only_collection (s : Source.Base p) (h : ¬Real σ p) :
    ∃ q, p = Schema.collect q ∧ Matrix true q ∧ ¬q.free false 3 ∧ ¬Caps q ∧ Gap σ q := by
  cases s with
  | ext => exact (h ((Small.spec Small.extension).mpr (fun r => ext r))).elim
  | pair =>
    obtain ⟨z,a⟩ := pair (σ 0) (σ 1)
    exact (h ⟨z,by simpa [Small.spec] using a⟩).elim
  | union =>
    obtain ⟨z,a⟩ := union_set (σ 0)
    exact (h ⟨z,by simpa [Small.spec] using a⟩).elim
  | separate m f => exact (h (separate m f σ)).elim
  | induction m f => exact (h (inducts m f σ)).elim
  | collect m f =>
    have g := (gap_iff m f).mp h
    refine ⟨_,rfl,m,f,fun c => ?_,g⟩
    obtain ⟨z,u⟩ := c σ
    obtain ⟨x,r,l⟩ := g.2 z
    obtain ⟨y,j,k⟩ := u x r
    exact l y j k

end R5KFairRegular
