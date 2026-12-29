import R5TRExtraComplete
import R5KBandsAudit
import R5KGraphCeilingTest
import R5KBandsForceEndpoint
import R5KBandsIterateFloor

/-! 普通全域上，标准词的秩和同一张公平图上的界。 -/
set_option autoImplicit false
noncomputable section
namespace R5KFairOrdinary
open Ordinal OmegaY.PTO Gap Thin GapStudy.Separation OneY.PairPTO
open R5KLowerGap (tip fourth star_lt Segment earlier localOrder)
open R5KLowerRestart.FairRun (graph order)
open R5KFullRoute
open R5KFairCompile (Inc)
open R5TRExtraComplete (globalWO)

abbrev W := omegaType
abbrev B := R5AdmissibleDomain.B globalWO
abbrev ρ := @typein BTBMS.Std BTBMS.Std.lt globalWO
abbrev ac := globalWO.wf.apply tip
abbrev o : OrderD := order ac
abbrev Θ := R5KGraphCeiling.limit o
abbrev A := Inc o graph.a
abbrev M := mass o

/-- 局部严格初段与普通全域使用同一个地址。 -/
theorem height_eq (z : Segment) : height ac z = ρ z.val := by
  letI := globalWO
  letI := localOrder ac
  let i : InitialSeg earlier BTBMS.Std.lt := {
    toFun := Subtype.val
    inj' := Subtype.val_injective
    map_rel_iff' := Iff.rfl
    mem_range_of_rel' := fun a b h => ⟨⟨b,_root_.trans h a.property⟩,rfl⟩ }
  exact (typein_apply i z).symm

theorem addresses : W ^ W < M ∧ M + omega0 ≤ height ac cut ∧
    height ac cut = ρ cut.val ∧ ρ cut.val < ρ tip ∧ ρ tip < ρ fourth ∧ ρ fourth < B := by
  letI := globalWO
  obtain ⟨a,b,c⟩ := R5KBandsAudit.atCut ac
  exact ⟨a,b,height_eq cut,(height_eq cut).symm.trans_lt (c.trans_eq (R5KLowerGap.rank_eq globalWO)),
    (typein_lt_typein _).mpr star_lt,typein_lt_type _ fourth⟩

theorem ordinary : W < κ ∧ W ^ W < Θ ∧ Θ < A ∧ Θ ^ Θ < A ∧
    omega0 ^ Θ = Θ ∧ omega0 ^ A = A ∧ M = A + 1 ∧ M + omega0 = A + omega0 ∧
    M + omega0 ≤ ρ cut.val ∧ ρ cut.val < ρ tip ∧ ρ tip < ρ fourth ∧ ρ fourth < B ∧
    B < Bare.pto R5UpperEnumeration.UNamed := by
  obtain ⟨_,u,e,a,b,c⟩ := addresses
  obtain ⟨l,h,m,d⟩ := R5KGraphCeiling.gaps o
  exact ⟨R5KStrictFinal.strict,l,R5KGraphCeiling.strict o,h,R5KGraphCeiling.fixed o,
    R5KGraphCeiling.topFixed o,m,d,u.trans_eq e,a,b,c,R5TRExtraComplete.upper_checked⟩

variable {Q : Declared.Order} {x : Ordinal.{0}}

theorem script (h : Q.otp ≤ W) : graph.Script o Q := R5KBandsForce.through o h

theorem games : (graph.Script o Q → Q.otp < Θ) ∧ (Handles Q ↔ Q.otp ≤ M) ∧
    (Handles Q → R5KBandsAudit.Named o Q) ∧
    (SourceTree Q → ((∃ n, Erase Q n) ↔ Q.otp < M + omega0)) :=
  ⟨R5KGraphCeiling.script,R5KFullRoute.exact o,R5KBandsAudit.named o,fun s => finite_iff o s.1⟩

theorem source_iff : (∃ Q : Declared.Order, SourceTree Q ∧ Q.otp = x) ↔ x < κ := by
  constructor
  · rintro ⟨Q,t,rfl⟩
    exact (epsilonAbove_lt _).trans (R5KClosure.strict_spectrum t.1)
  intro h
  obtain ⟨Q,p,e⟩ := R5KFairBoundary.spectrum h
  exact ⟨Q,source p,e⟩

/-- 真源并能原调度回应的精确谱。 -/
theorem joint : (∃ Q : Declared.Order, SourceTree Q ∧ Handles Q ∧ Q.otp = x) ↔
    x < κ ∧ x ≤ M := by
  constructor
  · rintro ⟨Q,p,t,rfl⟩
    exact ⟨source_iff.mp ⟨Q,p,rfl⟩,(R5KFullRoute.exact o).mp t⟩
  rintro ⟨h,l⟩
  obtain ⟨Q,t,rfl⟩ := source_iff.mpr h
  exact ⟨Q,t,(R5KFullRoute.exact o).mpr l,rfl⟩

abbrev H := Original.nextLimit W

theorem common : W ^ W < epsilonAbove W ∧ epsilonAbove W < H ∧ H ≤ κ ∧ H < Θ := by
  obtain ⟨r,s,_,_⟩ := R5KBandsIterate.window o
  obtain ⟨u,v,_⟩ := R5KBandsIterate.passage o
  exact ⟨R5KGraphCeiling.power (epsilonAbove_lt _) (epsilonAbove_fixed _),
    (R5KBandsIterate.bridge o).2.2.1,(R5KClosure.next_iff _).mp R5KStrictFinal.strict,
    r.trans (s.trans (u.trans v))⟩

theorem interval (low : W ≤ x) (h : x < H) :
    ∃ Q : Declared.Order, Q.otp = x ∧ R5KBandsAudit.Witness Q := by
  letI := o
  obtain ⟨_,_,l,r⟩ := common
  have t : Θ < M := (R5KGraphCeiling.strict o).trans (typein_lt_type _ graph.a)
  obtain ⟨Q,s,g,rfl⟩ := joint.mpr ⟨h.trans_le l,((h.trans r).trans t).le⟩
  exact ⟨Q,rfl,R5KBandsAudit.witness s low g⟩

#print axioms ordinary
#print axioms games
#print axioms common
#print axioms interval
end R5KFairOrdinary
