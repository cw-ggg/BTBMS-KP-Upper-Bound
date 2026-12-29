import R5KFairMobileUnionBound
set_option autoImplicit false
noncomputable section
namespace R5KFairMobileUnion
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobile
open R5KLowerRestart.FairRun (X graph)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairAudit R5KFairSimultaneous R5KFairSelect
open R5KWorlds (rank)
variable {α : Type} {w v u : World} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {i L m k n q : ℕ} {f g : X → X} {x : X} {A : N α} {σ : α → U} {τ : α → Obj}
  {a c : α} {F : Set Formula} {Γ : List (N α)} {s : Site} {r : List Bool}
variable {η : ℕ → U}
namespace Fork
abbrev pair := Formula.ex 2 Small.pairing.form
abbrev sep := Formula.ex 2 (Source.sep (.neg (.eq 0 4)))

def slots (j : ℕ) : Option Bool := if j = 1 then none else some false
abbrev point := extra Point.first.num
abbrev env := R5KLogic.extend init point ∘ slots

theorem sep_src : Source.Base sep :=
  .separate (.neg (.eq 0 4)) (by simp [Formula.free])

theorem pair_missing : Failure env pair := .pair (.inr (by
  change ¬Basic point; simp [R5KFairMobile.Basic,point,extra,R5KFairMobile.base]))

theorem sep_missing : Failure env sep := by
  apply Failure.sep _ (.neg (.eq 0 4)) (by simp [Formula.free])
  by_contra! e
  unfold Missing at e; push Not at e
  obtain ⟨z,h⟩ := e
  have row (x : U) : Mem V x z ↔ Mem V x point ∧ x ≠ base 0 := by
    have t := h x
    simp only [Real,Formula.Real,update_self,update_of_ne (by decide : (4 : ℕ) ≠ 0)] at t
    exact t
  cases z with
  | inr i => exact ((row (base 0)).mp trivial).2 rfl
  | inl i =>
    by_cases b : base i = base 0
    · obtain ⟨k,t⟩ := R5KFairOrdinal.pair 0 0
      have m : Mem V (base 0) (base k) := (t 0).mpr (.inl rfl)
      have ne : base k ≠ base 0 := fun e => wf.irrefl.irrefl (base 0) (e ▸ m)
      have a := (row (base k)).mpr ⟨trivial,ne⟩
      change Mem V (base k) (base i) at a
      rw [b] at a
      exact wf.asymmetric _ _ a m
    exact wf.irrefl.irrefl (base i) ((row (base i)).mpr ⟨trivial,b⟩)

abbrev matrix := N.bin true (tr slots true pair) (tr slots true sep)

theorem only_basic (o : OrderD) (y : U) : N.Holds V (R5KLogic.extend init y) matrix ↔ Basic y := by
  have e (p : Formula) (src : Source.Base p) :
      N.Holds V (R5KLogic.extend init y) (tr slots true p) ↔ Real (R5KLogic.extend init y ∘ slots) p :=
    tr_real (R5KFairRegular.matrix src) _ _ _
  rw [matrix,N.Holds,if_pos rfl,e pair .pair,e sep sep_src,pair_iff]
  refine ⟨fun t => t.1.2,fun b => ⟨⟨⟨0,rfl⟩,b⟩,?_⟩⟩
  by_contra no
  obtain ⟨i,h⟩ := (failure o sep_src no).extraParam
  apply h; simp only [comp_apply,slots]; split
  · exact b
  exact ⟨0,rfl⟩

theorem first_point (o : OrderD) (y : U) : First init matrix y ↔ y = point := by
  constructor
  · intro a
    rcases y with i|i
    · exact (a.1 ((only_basic o _).mpr ⟨i,rfl⟩)).elim
    have le := Point.first_le ⟨⟨[]⟩,i⟩
    rcases le.lt_or_eq with l|e
    · obtain ⟨_,bad⟩ := (only_basic o _).mp (a.2 point l); cases bad
    exact congrArg extra (congrArg Point.num e.symm)
  rintro rfl
  refine ⟨fun a => pair_missing.falseAt ((tr_real (R5KFairRegular.matrix .pair) _ _ _).mp a.1),?_⟩
  rintro (i|i) t
  · exact (only_basic o _).mpr ⟨i,rfl⟩
  exact ((Point.first_le ⟨⟨[]⟩,i⟩).not_gt t).elim

variable (d : Tree F false true [goal Q]) (p : pair ∈ F) (t : sep ∈ F)

def tree (d : Tree F false true [goal Q]) (p : pair ∈ F) (t : sep ∈ F) : Tree F false true [goal Q] :=
  .cut (.quant false matrix)
    (.weak (Γ := [.quant false matrix]) (by simp) (.all (.both (.source pair p .pair ⟨slots,rfl⟩)
      (.source sep t sep_src ⟨slots,rfl⟩))))
    (.weak (fun _ h => .tail _ h) d)

def site (b : Bool) : Site := ([b,false],if b then sep else pair)

theorem chosen (o : OrderD) (b : Bool) : Chosen (site b) env (tree d p t) [] init := by
  have root : FalseAt init [goal Q] := by
    obtain ⟨_,_,a⟩ := select d
    exact a.path.miss
  have f := (first_point o point).mpr rfl
  have neg : ¬N.Holds V init (.quant false matrix) := fun h => f.1 (h point)
  have one : FalseAt init [.quant false matrix] := by
    intro A j; obtain rfl := List.mem_singleton.mp j; exact neg
  have two : FalseAt (R5KLogic.extend init point) [matrix] := by
    intro A j; obtain rfl := List.mem_singleton.mp j; exact f.1
  rw [tree,Chosen]
  refine ⟨root,.inl ?_⟩
  rw [Chosen]; refine ⟨root.cons neg,?_⟩
  erw [Chosen.eq_8]; refine ⟨one,point,f,?_⟩
  erw [Chosen]; refine ⟨two,?_⟩
  cases b
  · left; erw [Chosen,Path]
    refine ⟨?_,rfl,slots,rfl,rfl⟩
    intro A j; obtain rfl := List.mem_singleton.mp j
    exact fun h => pair_missing.falseAt ((tr_real (R5KFairRegular.matrix .pair) _ _ _).mp h)
  right; erw [Chosen,Path]
  refine ⟨?_,rfl,slots,rfl,rfl⟩
  intro A j; obtain rfl := List.mem_singleton.mp j
  exact fun h => sep_missing.falseAt ((tr_real (R5KFairRegular.matrix sep_src) _ _ _).mp h)

/-- Even a non-minimizing run on this tree has to take the new branch. -/
theorem forced (a : Path s η (tree d p t) [] init) : s = site false ∨ s = site true := by
  rw [tree,Path] at a
  rcases a.2 with a|a
  · have b := a.data.1
    simp only [sites,Finset.mem_union,Finset.mem_singleton] at b
    exact b
  have neg := a.miss _ List.mem_cons_self
  exact (neg ((N.holds_dual ..).mpr fun h => pair_missing.falseAt
    ((tr_real (R5KFairRegular.matrix .pair) _ _ _).mp (h point).1))).elim

theorem both_records (j : Same o ρ Q i L m v) (ht : (tree d p t).height+1 < m)
    (cut : (tree d p t).cuts < m) :
    (∀ b, RecordAt o ρ Q i L v (tree d p t) (site b) env ∧
      Gate o ρ Q i L v (site b) env (tree d p t) [] init) ∧
    ∀ s δ, Actual body o ρ Q (tree d p t) i L v s δ → s = site false ∨ s = site true := by
  constructor
  · intro b
    have c := chosen d p t o b
    have a := j.run ht cut c.path
    exact ⟨a,a.gate c⟩
  intro s δ a
  obtain ⟨_,b,_⟩ := recover_root a.root a.path le_rfl
  exact forced d p t b

theorem cost : (tree d p t).height = max 3 (d.height+1) + 1 ∧
    (tree d p t).cuts = max (max (size pair) (size sep) + 2) d.cuts := by
  simp only [tree,Tree.height,Tree.cuts,matrix,N.depth,depth_tr]
  omega
end Fork
end R5KFairMobileUnion
