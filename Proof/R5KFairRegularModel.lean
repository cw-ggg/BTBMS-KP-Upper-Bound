import R5KFairFamilies

/-! The accessible part of the singleton-family columns. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairRegular
open R5KFairCompile hiding member
open Function R5KLogic R5KLowerGap R5KFairFamilies
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KLowerRestart.FairRun (X graph)

abbrev Reg (x : Obj) := Acc member x
abbrev U := {x : Obj // Reg x}
def V : Relation U := fun _ x y => member x.val y.val
abbrev Real (σ : ℕ → U) (p : Formula) := p.Real V (fun _ => True) σ (fun _ _ => False)

variable {x y : Obj} {p : Formula} {σ : ℕ → U}

theorem closed (h : Reg x) : x.2 = [] := by
  induction h with
  | intro x _ ih =>
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a m
    have j : a ∈ letters x := List.mem_toFinset.mpr m
    rw [← R5KFairFamilies.support,names,Finset.mem_biUnion] at j
    obtain ⟨t,k,i⟩ := j
    have e := List.mem_toFinset.mp i
    by_cases b : t ∈ lanes (row x).1
    · obtain ⟨n,_,r,rfl⟩ := b; exact tower_empty n r a e
    rw [ih t (show member t x from ⟨fun _ => b,fun _ => k⟩)] at e
    cases e

theorem fixed_reg (f : X → X) (h : Reg x) : shift f x = x := by exact Prod.ext rfl (by simp [shift,closed h])
theorem avail (w : World) (h : Reg x) : Avail w x := by simp [Avail,closed h]

theorem acc_num (i : ℕ) : Reg (num i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    constructor
    intro t m
    obtain ⟨j,l,rfl⟩ := (num_mem _ _).mp m
    exact ih _ l

def small : U := ⟨atom 0, .intro _ (by
  intro t m; obtain ⟨i,rfl⟩ := (omega_iff _).mp m; exact acc_num i)⟩
def large : U := ⟨atom 1, .intro _ (by
  intro t m; rcases (large_iff _).mp m with rfl|⟨i,rfl⟩
  · exact small.property
  exact acc_num i)⟩

theorem wf : WellFounded (Mem V) := by
  refine ⟨fun ⟨x,h⟩ => ?_⟩
  induction h with
  | intro x _ ih =>
    constructor
    intro t m
    exact ih t.val m

theorem absolute (m : Matrix true p) (σ : ℕ → U) : Real σ p ↔ Sat (Subtype.val ∘ σ) p :=
  Matrix.absolute m (Function.Embedding.subtype _) (fun _ _ => Iff.rfl)
    (fun a z e => ⟨⟨z,a.property.inv e⟩,rfl⟩) (fun _ => rfl)

theorem ext {x y : U} (h : ∀ z, Mem V z x ↔ Mem V z y) : x = y := by
  apply Subtype.ext; apply R5KFairFamilies.extensional
  intro z
  exact ⟨fun m => (h ⟨z,x.property.inv m⟩).mp m,fun m => (h ⟨z,y.property.inv m⟩).mpr m⟩

theorem repr {s : Set Obj} (t : Tame s) (r : ∀ u ∈ s, Reg u) :
    ∃ z : U, ∀ u, member u z.val ↔ u ∈ s := by
  obtain ⟨a,d,e,_⟩ := graph.pair 0
  let w : World := ⟨d,{a.val},by simpa using (show a.val < d.val from e),∅,0⟩
  obtain ⟨z,_,h⟩ := represent t (w := w) (fun u m => avail w (r u m))
  exact ⟨⟨z,.intro z (fun u m => r u ((h _).mp m))⟩,h⟩

theorem pair (x y : U) : ∃ z : U, Graph.Double V z x y := by
  obtain ⟨z,h⟩ := repr (finite_tame (Set.Finite.insert x.val (Set.finite_singleton y.val))) (by
    rintro _ (rfl|rfl); exact x.property; exact y.property)
  exact ⟨z,fun t => (h t.val).trans (or_congr Subtype.val_inj Subtype.val_inj)⟩

theorem union_set (x : U) : ∃ z : U, ∀ t, Mem V t z ↔ ∃ y, Mem V y x ∧ Mem V t y := by
  obtain ⟨z,h⟩ := repr (tame_join x.val) (fun _ ⟨_,a,b⟩ => (x.property.inv a).inv b)
  refine ⟨z,fun t => (h t.val).trans ?_⟩
  exact ⟨fun ⟨y,a,b⟩ => ⟨⟨y,x.property.inv a⟩,a,b⟩,fun ⟨y,a,b⟩ => ⟨y.val,a,b⟩⟩

theorem separate (m : Matrix true p) (f : ¬p.free false 2) (σ : ℕ → U) :
    Real σ (.ex 2 (Source.sep p)) := by
  obtain ⟨z,h⟩ := repr (tame_selected m (Subtype.val ∘ σ)) (fun _ a => (σ 1).property.inv a.1)
  refine ⟨z,(absolute (Source.sep_small m) _).mpr ?_⟩
  rw [comp_update]
  simp (disch := decide) only [Sat,Source.sep,Formula.Real,every_real,Formula.real_imp,
    bel,update_self,update_of_ne,update_comm (show (2 : ℕ) ≠ 0 by decide),Formula.real_update f]
  exact ⟨fun x => (h x).mp,fun x b e => (h x).mpr ⟨b,e⟩⟩

theorem inducts (m : Matrix false p) (f : ¬p.free false 1) (σ : ℕ → U) :
    Real σ (Schema.foundation p) := by
  rw [Real,Schema.foundation_real m f]
  exact fun step x => wf.induction x step

end R5KFairRegular
