import R5PosClosureWindow
set_option autoImplicit false
noncomputable section
namespace R5Pos.Closure
open Ordinal R5AdmissibleDomain
open scoped Ordinal
variable {ι : Type*} [Small.{0} ι] {α θ : Ordinal.{0}}

abbrev height (f : ι → Ordinal.{0}) := ⨆ i, Order.succ (f i)

abbrev familyD (f : ι → Ordinal.{0}) (i : ι) := diag (f i)

theorem fixed_iff (f : ι → Ordinal.{0}) : (∀ i, familyD f i α = α) ↔
    ∀ i : Set.Iio (height f), lower (height f) i α = α := by
  constructor
  · intro p i
    obtain ⟨j,h⟩ := Ordinal.lt_iSup_iff.mp i.property
    exact descend (p j) (Order.lt_succ_iff.mp h)
  intro p i
  exact p ⟨f i,(Order.lt_succ (f i)).trans_le (Ordinal.le_iSup (fun j => Order.succ (f j)) i)⟩

theorem next_eq (f : ι → Ordinal.{0}) (α : Ordinal.{0}) :
    nfpFamily (familyD f) α = nfpFamily (lower (height f)) α := by
  apply le_antisymm
  · exact nfpFamily_le_fp (f:=familyD f) (fun i => (H _).continuous.monotone) (le_nfpFamily _ _)
      (fun i => ((fixed_iff f).mpr (fun j => nfpFamily_fp (f:=lower (height f)) (i:=j) (H _).continuous α) i).le)
  exact nfpFamily_le_fp (f:=lower (height f)) (fun i => (H _).continuous.monotone) (le_nfpFamily _ _)
    (fun i => ((fixed_iff f).mp (fun j => nfpFamily_fp (f:=familyD f) (i:=j) (H _).continuous α) i).le)

theorem enum_eq [Nonempty ι] (f : ι → Ordinal.{0}) :
    derivFamily (familyD f) = (H (height f)).fn := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have p : height f ≠ 0 := ((Order.bot_lt_succ (f j)).trans_le (Ordinal.le_iSup _ j)).ne'
  rw [above p]
  have e : Set.range (derivFamily (familyD f)) = Set.range (derivFamily (lower (height f))) := by
    apply Set.ext
    intro x
    rw [mem_range_derivFamily (f:=familyD f) (fun _ => (H _).continuous),
      mem_range_derivFamily (f:=lower _) (fun _ => (H _).continuous)]
    exact fixed_iff f
  exact (enumOrd_range (isNormal_derivFamily _).strictMono).symm.trans
    ((congrArg enumOrd e).trans (enumOrd_range (isNormal_derivFamily _).strictMono))

theorem enum_lt [Nonempty ι] (w : GlobalWO) (f : ι → Ordinal.{0}) (α : Ordinal.{0}) :
    derivFamily (familyD f) α < B w ↔ height f < B w ∧ α < B w := by
  rw [enum_eq]
  exact ⟨fun h => ⟨first_strict.le_apply.trans_lt (((H _).normal.monotone bot_le).trans_lt h),
    (H _).normal.strictMono.le_apply.trans_lt h⟩,fun h => fn_closed w h.1 h.2⟩

theorem next_lt (w : GlobalWO) (f : ι → Ordinal.{0}) (α : Ordinal.{0}) :
    nfpFamily (familyD f) (Order.succ α) < B w ↔ height f < B w ∧ α < B w := by
  rw [next_eq]
  exact ⟨fun h => ⟨(ClosureGraph.cost_ge _ _).trans_lt h,(ClosureGraph.cost_gt _ _).trans h⟩,
    fun h => strict w h.1 h.2⟩

theorem exact_boundary [Nonempty ι] (w : GlobalWO) (f : ι → Ordinal.{0}) :
    derivFamily (familyD f) 0 = B w ↔ height f = B w := by
  rw [enum_eq]
  exact ⟨fun h => first_strict.injective (h.trans (endpoint w).symm),fun h => h ▸ endpoint w⟩

#print axioms enum_eq
#print axioms enum_lt
#print axioms next_lt
#print axioms exact_boundary
end R5Pos.Closure
