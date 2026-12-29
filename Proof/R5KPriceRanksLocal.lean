import R5KPriceRanksBands
import R5KStrictAudit
set_option autoImplicit false
noncomputable section
namespace R5KPriceRanks
open R5KLowerRestart R5KFullRoute Ordinal OmegaY.PTO Gap
open R5KLowerRestart.FairRun (graph order)
open R5KLowerGap (tip)

/-- The two indices of the model denote key length and band count. -/
theorem layers (o : OrderD) (K r : ℕ) : mu K r ≤ @typein D (· < ·) o graph.a := by
  letI := o
  letI : Countable FairRun.X := Function.Injective.countable
    (f:=fun x : FairRun.X => (x.born,x.original))
    (fun _ _ l => Route.Name.ext (Prod.mk.inj l).1 (Prod.mk.inj l).2)
  obtain ⟨W⟩ := Moving.allBands K r
  exact W.minimal.trans_eq (type_subrel ((· < ·) : D → D → Prop) graph.a)

theorem chain (o : OrderD) : capacity < total ∧ total ≤ mu 1 1 ∧
    mu 1 1 < OneY.PairPTO.alpha ∧ OneY.PairPTO.alpha < omegaType ∧
    omegaType < κ ∧ omegaType ≤ @typein D (· < ·) o graph.a ∧ omegaType < mass o :=
  ⟨smaller,full.2 _,unary_lt,R5KIndexedHost.belowOmega,R5KStrictFinal.strict,
    Moving.below o,Moving.highMass o⟩

theorem atStar (ac : Acc BTBMS.Std.lt tip) :
    total < omegaType ∧ omegaType < mass (order ac) ∧
    mass (order ac) + omega0 ≤ height ac cut ∧ height ac cut < R5KLowerGap.rho ac :=
  ⟨all_lt.trans R5KIndexedHost.belowOmega,Moving.highMass _,margin ac FairRun.route (order ac)⟩

theorem ordinary (o : IsWellOrder BTBMS.Std BTBMS.Std.lt) :
    letI := o
    omegaType + omega0 < typein BTBMS.Std.lt tip ∧
      typein BTBMS.Std.lt tip < type BTBMS.Std.lt := by
  letI := o
  obtain ⟨_,l,h,t⟩ := atStar (o.wf.apply tip)
  exact ⟨((add_le_add l.le (le_refl omega0)).trans h).trans_lt
    (t.trans_eq (R5KLowerGap.rank_eq o)),typein_lt_type _ _⟩

theorem plays_bad {Q : Declared.Order} (bad : ¬ OrderD) : Handles Q := by
  have fail : ¬WellFounded ((· < ·) : D → D → Prop) := by
    intro h
    letI : IsWellFounded D (· < ·) := ⟨h⟩
    exact bad IsWellOrder.mk
  rw [WellFounded.wellFounded_iff_has_min] at fail
  push Not at fail
  obtain ⟨S,⟨x,hx⟩,low⟩ := fail
  let R (_ : Row Q) (G : Stage) (i : ℕ) := ∃ y ∈ S, ∃ t, y.val.born ≤ t ∧
    G = FairRun.route.graph t ∧ i = FairRun.route.pos y.val t
  refine ⟨R,?_,?_⟩
  · intro _
    obtain ⟨t,l,h⟩ := reply (x:=FairRun.b) (s:=0) le_rfl x.property
    exact ⟨_,_,h,x,hx,t,l,rfl,rfl⟩
  rintro _ G i ⟨y,hy,t,k,rfl,rfl⟩ _ _ _
  obtain ⟨z,m,u⟩ := low y hy
  obtain ⟨s,l,h⟩ := reply k (y:=z.val) u
  exact ⟨_,_,h,z,m,s,l,rfl,rfl⟩

theorem handles_iff {Q : Declared.Order} : Handles Q ↔ ∀ o : OrderD, Q.otp ≤ mass o := by
  refine ⟨fun h o => (R5KFullRoute.exact o).mp h,fun h => ?_⟩
  by_cases t : OrderD
  · exact (R5KFullRoute.exact t).mpr (h t)
  exact plays_bad t

theorem through {Q : Declared.Order} (h : Q.otp ≤ Order.succ omegaType) : Handles Q :=
  handles_iff.mpr fun o => h.trans (Order.succ_le_iff.mpr (Moving.highMass o))

#print axioms chain
#print axioms atStar
#print axioms ordinary
#print axioms through
end R5KPriceRanks
