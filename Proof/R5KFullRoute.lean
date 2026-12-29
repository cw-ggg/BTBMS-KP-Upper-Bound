import R5KFullRouteSource
import R5KFullRouteUniform

/-! The endpoint is uniform. No proof needs to use the same finite
program, the same source parameters, or the same set of discarded rows. -/
set_option autoImplicit false
noncomputable section
namespace R5KFullRoute
open Ordinal OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin GapStudy.Separation R5KLogic
open R5KLowerRestart R5KLowerRestart.FairRun R5KLowerGap
open R5KFairSimultaneous
variable {Q : Declared.Order} {o : OrderD}

theorem host (h : Critical o Q) : ∃ P : Declared.Order, Slice Q P ∧ Handles P ∧
    ¬graph.Script o P ∧ ∃ e : ((· < ·) : D → D → Prop) ≃r Prior P,
    ∀ A : Route, ∃ z : A.Name → X, Simulation A route z ∧ z A.last = b ∧
    ∃ f : Set.Iio A.last → Row P, (∀ x y, Prior P (f x) (f y) ↔ x < y) ∧
      ∀ x, (e.symm (f x)).val = z x.val := by
  letI := o
  have l : mass o < Q.otp := ((lt_add_iff_pos_right _).mpr omega0_pos).trans_eq h.unique.symm
  obtain ⟨P,s,k⟩ := slice h.tree.1 l
  letI := P.wo
  obtain ⟨e⟩ := type_eq.mp k.symm
  refine ⟨P,s,(exact o).mpr k.le,fun d => k.not_lt (script_lt d),e,?_⟩
  intro A
  obtain ⟨z,r,_,a⟩ := universal A
  let g (x : Set.Iio A.last) : D := ⟨z x.val,(r.mono x.property).trans_eq a⟩
  refine ⟨z,r,a,fun x => e (g x),fun x y => e.map_rel_iff.trans r.mono.lt_iff_lt,?_⟩
  intro x
  exact congrArg Subtype.val (e.symm_apply_apply (g x))

/-- A tree with a genuine critical proper cut, entirely within one code. -/
def Obstruction (o : OrderD) := ∃ Q P, SourceTree Q ∧ Slice Q P ∧ Critical o P

theorem obstruction_iff (o : OrderD) : Obstruction o ↔ ceiling o < κ := by
  constructor
  · rintro ⟨Q,P,t,u,v⟩
    exact (v.unique.symm.trans_lt (slice_lt u)).trans_le (Bare.otp_le t.1)
  intro l
  obtain ⟨Q,p,k⟩ : ∃ Q, provable Q ∧ ceiling o < Q.otp := by
    by_contra! no
    exact l.not_ge (Bare.pto_le no)
  obtain ⟨P,s,h⟩ := slice p k
  exact ⟨Q,P,source p,s,critical s.2.1 h⟩

variable (ac : Acc BTBMS.Std.lt tip)

theorem frontier : κ ≤ height ac cut ∨ Obstruction (order ac) := by
  have m := (margin ac route (order ac)).1
  rcases le_or_gt κ (ceiling (order ac)) with l|l
  · exact .inl (l.trans m)
  exact .inr ((obstruction_iff _).mpr l)

theorem strict_of_finite (d : ∀ Q, SourceTree Q → ∃ n, Erase Q n) :
    κ ≤ height ac cut ∧ κ < rho ac := by
  obtain ⟨s,l⟩ := margin ac route (order ac)
  have k : κ ≤ ceiling (order ac) := Bare.pto_le fun Q p =>
    ((finite_iff (order ac) p).mp (d Q (source p))).le
  exact ⟨k.trans s,(k.trans s).trans_lt l⟩

theorem fromTrees (d : FromTrees) :
    κ ≤ mass (order ac) ∧ κ + omega0 ≤ height ac cut ∧ κ < rho ac := by
  have k : κ ≤ mass (order ac) := by
    apply Bare.pto_le
    intro Q p
    obtain ⟨_,F,h,t,m,v,l,r⟩ := source p
    exact (exact (order ac)).mp (d Q F t m h.finite h.trueSource v l r)
  obtain ⟨s,l⟩ := margin ac route (order ac)
  have t := (add_le_add k (le_refl omega0)).trans s
  exact ⟨k,t,((lt_add_iff_pos_right _).mpr omega0_pos).trans (t.trans_lt l)⟩

theorem ordinary (wo : IsWellOrder BTBMS.Std BTBMS.Std.lt)
    (d : ∀ Q, SourceTree Q → ∃ n, Erase Q n) :
    letI := wo
    κ < typein BTBMS.Std.lt tip ∧ κ < type BTBMS.Std.lt := by
  letI := wo
  have l := (strict_of_finite (wo.wf.apply tip) d).2.trans_eq (rank_eq wo)
  exact ⟨l,l.trans (typein_lt_type _ _)⟩

/-- Test only finite trees of numerical challenges. The source and menu
are fixed before choosing the horizon. -/
theorem from_tests (d : R5KLowerGap.Record.FromTrees (fun Q => ∃ M : Menu Q, Tests M)) :
    κ + omega0 ≤ height ac cut ∧ κ < rho ac := by
  have c : FromTrees := by
    intro Q F t m f s v l r
    obtain ⟨_,h⟩ := d Q F t m f s v l r
    exact h.handles
  exact (fromTrees ac c).2

/-- Even a real K tree admitting the original Script needs input-sensitive
choices. One immediate output per request is sufficient in this example. -/
theorem exampleTree (o : OrderD) : ∃ Q, SourceTree Q ∧ graph.Script o Q ∧
    (∃ M : Menu Q, Tests M ∧ ∀ u x, (M u x).card = 1) ∧
    ¬∃ M : Menu Q, Tests M ∧ Fixed M := by
  obtain ⟨Q,_,_,_,e,p,_,_,_,_,_,_,s⟩ := R5KFairLevels.exampleSource
  refine ⟨Q,source p,s o,singleton (script_handles (s o)),?_⟩
  intro f
  have high : omega0 < (omega0 : Ordinal.{0}) ^ omega0 := by
    simpa using (isNormal_opow one_lt_omega0).strictMono one_lt_omega0
  exact (high.trans (Order.lt_succ _)).not_ge (e.ge.trans ((fixed_iff o).mp f).le)

#print axioms host
#print axioms obstruction_iff
#print axioms frontier
#print axioms fromTrees
#print axioms from_tests
#print axioms ordinary
#print axioms exampleTree
end R5KFullRoute
