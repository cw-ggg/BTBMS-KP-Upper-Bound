import R5KFixedTestsPrice
set_option autoImplicit false
noncomputable section
namespace R5KFixedTests
open Ordinal OmegaY.PTO.Gap R5KVarySeed.Game
open R5KWorlds (rank)
open R5KFairCompile (OrderD Inc)
open R5KIndexedHost (RealSource real exactSource)
open R5KFairBoundary (peak PairAt)
open R5KFairCheckpoint (target Reached Both sourceAt)
open R5KLowerRestart.FairRun (graph)
open R5KVarySeed.Fixed (cap)
variable {o : OrderD} {P Q : Declared.Order} {i n : ℕ} {x : O} {μ ν : ℕ → O}

/-- μ 是原两方共同收费的最小秩，ν 是动态方最小秩。 -/
structure Boundary (o : OrderD) (μ ν : ℕ → O) : Prop where
  pair : R5KFairBoundary.Boundary o μ
  dyn : Prices o ν
  low : peak ν < target
  high : peak ν ≤ Inc o graph.a

def delta (μ ν : ℕ → O) := max (peak μ) (peak ν)

theorem obstruction (h : ¬Cofinal o) : ∃ μ ν, Boundary o μ ν := by
  have old : ¬R5KFairCheckpoint.Cofinal o := fun t => h fun x l => .inl (t x l)
  obtain ⟨μ,a⟩ := R5KFairBoundary.obstruction old
  unfold Cofinal at h
  push Not at h
  obtain ⟨x,k,t⟩ := h
  obtain ⟨Q,i,p,e⟩ := sourceAt k
  have d := (not_not.mp (mt (jointPoint (real p)).mpr (show ¬Joint o (rank Q i) by rwa [e]))).2
  obtain ⟨ν,b⟩ := pricesExist (P:=Q) fun n => ⟨i,d n⟩
  have l := ((b.all Q i).mp d).trans_lt (e.trans_lt k)
  refine ⟨μ,ν,a,b,l,?_⟩
  by_contra! s
  obtain ⟨R,j,_,eq⟩ := sourceAt (s.trans l)
  exact s.not_ge (((b.all R j).mp (launch eq.ge)).trans_eq eq)

namespace Boundary
variable (a : Boundary o μ ν)
include a

theorem bounds : cap ≤ delta μ ν ∧ delta μ ν < target ∧ delta μ ν ≤ Inc o graph.a :=
  ⟨a.dyn.bottom.trans (le_max_right ..),max_lt a.pair.low a.low,max_le a.pair.top a.high⟩

theorem stage (n : ℕ) (Q : Declared.Order) (i : ℕ) :
    PairAt o (15+n) Q i ∧ Dynamic o (15+n) Q i ↔ max (μ n) (ν n) ≤ rank Q i := by
  rw [a.pair.law,a.dyn.law,max_le_iff]

theorem all (Q : Declared.Order) (i : ℕ) : Triple o Q i ↔ delta μ ν ≤ rank Q i := by
  rw [Triple,a.pair.toPrices.both,a.dyn.all,delta,max_le_iff]

theorem dynamic (x : O) : OpenAt o x ↔ x < peak ν := by
  constructor
  · intro r
    obtain ⟨Q,i,_,e⟩ := sourceAt a.low
    exact lt_of_not_ge fun l => r.excludes (e.le.trans l) ((a.dyn.all Q i).mpr e.ge)
  intro l
  obtain ⟨Q,i,p,e⟩ := sourceAt (l.trans a.low)
  obtain ⟨n,k⟩ := not_forall.mp (mt (a.dyn.all Q i).mp (e.trans_lt l).not_ge)
  exact e ▸ ofPoint (real p) k

theorem joint (x : O) : Joint o x ↔ x < delta μ ν := by
  rw [Joint,a.pair.reached,a.dynamic,delta,lt_max_iff]

theorem below (l : Q.otp < delta μ ν) : graph.Script o Q := by
  rcases lt_max_iff.mp l with g|g
  · exact a.pair.toPrices.below g
  exact a.dyn.below g

theorem lasts (Q : Declared.Order) :
    (∀ n, ∃ i, PairAt o n Q i ∧ Dynamic o n Q i) ↔ delta μ ν ≤ Q.otp := by
  letI := Q.full.wo
  constructor
  · intro h
    refine max_le ((a.pair.toPrices.lasts Q).mp fun n => ?_) ?_
    · obtain ⟨i,p,_⟩ := h n
      exact ⟨i,p⟩
    by_contra! l
    apply (a.dyn.pad l).not_ge
    apply Ordinal.iSup_le
    intro n
    obtain ⟨i,_,d⟩ := h (15+n)
    exact ((a.dyn.law n Q i).mp d).trans (typein_lt_type Q.full.lt i).le
  intro h n
  have l : max (μ n) (ν n) < delta μ ν :=
    max_lt ((a.pair.toPrices.strict n).trans_le (le_max_left ..))
      ((a.dyn.strict n).trans_le (le_max_right ..))
  obtain ⟨i,e⟩ := typein_surj Q.full.lt (l.trans_le (h.trans Q.bound))
  obtain ⟨b,d⟩ := (a.stage n Q i).mpr e.ge
  exact ⟨i,b.lower (by omega),d.lower (by omega)⟩

theorem witness : ∃ Q : Declared.Order, Q.otp = delta μ ν ∧ Q.full.otp = delta μ ν ∧
    RealSource Q ∧ (∀ n, ∃ i, PairAt o n Q i ∧ Dynamic o n Q i) ∧ ∀ i, ¬Triple o Q i := by
  obtain ⟨Q,e,p⟩ := exactSource a.bounds.2.1
  have k : Q.full.otp = delta μ ν := by
    unfold delta at e ⊢
    rcases le_total (peak μ) (peak ν) with h|h
    · rw [max_eq_right h] at e ⊢; exact a.dyn.atPeak e
    rw [max_eq_left h] at e ⊢; exact a.pair.toPrices.atPeak e
  letI := Q.full.wo
  exact ⟨Q,e,k,p,(a.lasts Q).mpr e.ge,fun i b => (typein_lt_type Q.full.lt i).not_ge
    (k.le.trans ((a.all Q i).mp b))⟩

end Boundary

/-- 共尾检验可以只看 cap 以上的精确真源，在原域上作一次整段排除。 -/
def Criterion (o : OrderD) := ∀ x, cap ≤ x → x < target →
  ∃ Q : Declared.Order, Q.otp = x ∧ RealSource Q ∧
    ∃ n, ∀ i, ¬(PairAt o n Q i ∧ Dynamic o n Q i)

theorem sufficient (h : Criterion o) : Cofinal o := by
  by_contra bad
  obtain ⟨μ,ν,a⟩ := obstruction bad
  obtain ⟨Q,e,_,n,t⟩ := h _ a.bounds.1 a.bounds.2.1
  obtain ⟨i,c⟩ := (a.lasts Q).mpr e.ge n
  exact t i c

#print axioms obstruction
#print axioms Boundary.joint
#print axioms Boundary.witness
#print axioms sufficient
end R5KFixedTests
