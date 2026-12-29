import R5KHostAddressSeal

/-! 在机器的原标签上选取整块。选择只依赖位化程序号，同码的所有证明共用内坐标。 -/
set_option autoImplicit false
noncomputable section
namespace R5KHostAddress
open Ordinal OneY.PairPTO OneY.PairPTO.ACA Calibration OmegaY.PTO.Gap
open R5KFullRoute R5KFairOrdinary R5KUniformSource
open scoped Ordinal Classical

abbrev C := min κ A

theorem high : ω < C := R5KBandsAudit.large.trans (lt_min R5KStrictFinal.strict (R5KBandsIterate.start o))

theorem jump {α : O} (h : α < C) : epsilonAbove α < C := R5KBandsIterate.eps o h

theorem plus {α β : O} (h : α < C) (l : β < C) : α + β < C := by
  have m := max_lt h l
  have u := epsilonAbove_lt (max α β)
  have p := isPrincipal_add_omega0_opow (epsilonAbove (max α β))
  rw [epsilonAbove_fixed] at p
  exact (p ((le_max_left ..).trans_lt u) ((le_max_right ..).trans_lt u)).trans (jump m)

theorem narrow {α : O} (h : α < C) : width α < C := by
  have u := epsilonAbove_lt (max ω α)
  exact (closed (epsilonAbove_fixed _) ((le_max_left ..).trans_lt u)
    ((le_max_right ..).trans_lt u)).trans (jump (max_lt high h))

/-- 只用位化号选证书，不用行、不用证明票号。 -/
def Eligible (r : ℕ) := ∃ B T : Presentation, Seal B T ∧ B.otp < C ∧ r = indexOf (Raw.bit T.index)

def Approved (a : ℕ) := test a ∧ Eligible a.unpair.2

/-- 证书中保留程序和比较关系。若能按闭包程序解码，优先使用逐层的坐标。 -/
def Layered (B : Presentation) := ∃ E : Presentation, ω ≤ E.otp ∧ B = R5KClosure.whole E

structure Guide (r : ℕ) where
  src : Presentation
  dst : Presentation
  cert : Seal src dst
  small : src.otp < C
  bit : r = indexOf (Raw.bit dst.index)

variable {r a : ℕ}

def guide (v : Eligible r) : Guide r :=
  let e := v.choose_spec.choose_spec
  ⟨_,_,e.1,e.2.1,e.2.2⟩

def Guide.size (g : Guide r) := width g.src.otp

theorem Guide.low (g : Guide r) : g.size < C := narrow g.small

def inner (B : Presentation) : Chart B.lt B.otp := by
  by_cases u : Layered B
  · have t := u.choose_spec
    rw [t.2,exact_height _ t.1]
    exact tower _ t.1
  exact Chart.rank B.wo

set_option maxHeartbeats 1600000 in
def Guide.chart (g : Guide r) : Chart (standard r) g.size := by
  rw [congrArg standard g.bit,bitRelation _ g.cert.plain,standard_order,g.cert.actual.choose_spec]
  apply guard (inner g.src) (Raw.active g.src g.cert.actual.choose RawModel.standardModel)
  intro x a i h
  open R5KClosure in
    have l : standard (indexOf g.src.index) (lab (digit x (i+1))) (lab (digit x i)) := a.2 i h
    rwa [standard_order] at l

theorem admitStamp {B T : Presentation} (s : Seal B T) (k : B.otp < C) (n : ℕ) :
    Approved (stamp n T.index) ↔ Derivation.accepts n (Syntax.lastWO T.index) := by
  have v : Eligible (stamp n T.index).unpair.2 := ⟨B,T,s,k,by simp [stamp,R5KSeedSource.tag]⟩
  exact (and_iff_left v).trans (stamp_test n _ s.plain)

theorem stamped {B T : Presentation} (s : Seal B T) (k : B.otp < C) :
    ∃ n, Approved (stamp n T.index) := by
  obtain ⟨n,u⟩ := (Derivation.original _).mpr s.proof
  exact ⟨n,(admitStamp s k n).mpr u⟩

theorem cofinal {ξ : O} (h : ξ < C) : ∃ (Q : Declared.Order) (T : Presentation) (n : ℕ),
    SourceTree Q ∧ Q.otp = max ω ξ ∧ Seal (R5KClosure.whole Q.full) T ∧
    Approved (stamp n T.index) ∧ epsilonAbove ξ < T.otp ∧ T.otp < C := by
  have w := max_lt high h
  obtain ⟨Q,e,p,_⟩ := (R5KBandsIterate.precise o).mpr w
  have b := (R5KFairLevels.padding Q).trans_lt (plus high (e.trans_lt w))
  have q := (e.ge.trans Q.bound)
  have j := exact_height Q.full ((le_max_left ..).trans q)
  have u := j.trans_lt (jump b)
  obtain ⟨T,s⟩ := protect (R5KClosure.primitive Q.full) (R5KClosure.arithmetic Q p.1)
  obtain ⟨n,v⟩ := stamped s u
  have low := epsilonAbove_le (((le_max_right ..).trans q).trans_lt (epsilonAbove_lt _))
    (epsilonAbove_fixed _)
  exact ⟨Q,T,n,source p.1,e,s,v,low.trans_lt (j.symm.trans_lt s.growth),
    (s.chart.le T.wo).trans_lt (narrow u)⟩

end R5KHostAddress
