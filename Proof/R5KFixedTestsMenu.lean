import R5KFixedTestsBoundary
set_option autoImplicit false
noncomputable section
namespace R5KFixedTests
open Ordinal OmegaY.PTO.Gap R5KWorlds R5KLogic R4Logic OneY.PairPTO.ACA.Second
open R5KFairCompile (OrderD Inc bank width)
open R5KFairAudit (fuel)
open R5KFairSelect R5KFairEscape R5KFairSimultaneous
open R5KIndexedHost (RealSource exactSource)
open R5KFairBoundary (peak PairAt Unbounded Recurs recur)
open R5KFairCheckpoint (target sourceAt)
open R5KLowerRestart.FairRun (order)
open R5KLowerGap (tip rho)
open R5KVarySeed.Fixed (cap)
open R5KVarySeed.Game (O)
variable {o : OrderD} {Q : Declared.Order} {i n : ℕ} {x : O} {μ ν : ℕ → O}

/-- 共尾性的逆向验算。整段排除所用一档依赖序型和程序。 -/
theorem necessary (h : Cofinal o) (l : cap ≤ Q.otp) (k : Q.otp < target) :
    ∃ n, ∀ i, ¬(PairAt o n Q i ∧ Dynamic o n Q i) := by
  obtain ⟨P,j,_,e⟩ := sourceAt k
  have t := (h _ k).excludes e.le
  have b := R5KFairLevels.padding Q
  rw [R5KIndexedHost.absorb ((R5KIndexedHost.lowerZeta.trans zetaCap).le.trans l)] at b
  letI := Q.full.wo
  by_contra! a
  apply t
  have d (n : ℕ) : PairAt o n P j ∧ Dynamic o n P j := by
    obtain ⟨i,u,v⟩ := a n
    have r : rank Q i ≤ rank P j := ((typein_lt_type Q.full.lt i).le.trans b).trans_eq e.symm
    exact ⟨u.above r,v.above r⟩
  exact ⟨fun n => (d n).1,fun n => (d n).2⟩

theorem criterion : Cofinal o ↔ Criterion o := by
  refine ⟨fun h x l k => ?_,sufficient⟩
  obtain ⟨Q,e,p⟩ := exactSource k
  exact ⟨Q,e,p,necessary h (l.trans_eq e.symm) (e.trans_lt k)⟩

/-- 在旧 Recurs 的同一实际标记、同一档位附加动态核心。世界各自选取。 -/
def Recurring (o : OrderD) (Q : Declared.Order) (F : Set Formula) (D : Set ℕ) (L : ℕ → ℕ) :=
  ∃ addr : Task F Q → Site, Recurs o Q (fun i l m n => i ∈ D ∧ l = L m ∧
    n = 15 + bank l (fuel l m) ∧ Dynamic o n Q i) addr

theorem Boundary.recurring (a : Boundary o μ ν) (h : delta μ ν ≤ Q.otp) (F : Set Formula)
    {D : Set ℕ} (co : Unbounded Q D) (L : ℕ → ℕ) (b : ∀ m, width Q m ≤ L m) :
    Recurring o Q F D L := by
  apply recur
  intro m
  let n := bank (L m) (fuel (L m) m)
  have l : max (μ n) (ν n) < delta μ ν :=
    max_lt ((a.pair.toPrices.strict n).trans_le (le_max_left ..))
      ((a.dyn.strict n).trans_le (le_max_right ..))
  obtain ⟨i,j,k⟩ := co _ (l.trans_le h)
  obtain ⟨u,v⟩ := (a.stage n Q i).mpr k
  exact ⟨i,L m,m,15+n,le_rfl,⟨j,rfl,rfl,v⟩,u,b m,by unfold n; omega⟩

theorem Recurring.paid {F : Set Formula} {D : Set ℕ} {L : ℕ → ℕ} (h : Recurring o Q F D L)
    (n : ℕ) : ∃ i, PairAt o n Q i ∧ Dynamic o n Q i := by
  obtain ⟨_,_,g⟩ := h
  obtain ⟨x,t,l,⟨_,_,e,d⟩,_⟩ := g n ∅
  have k : n ≤ x.n := by rw [e]; unfold bank fuel; omega
  exact ⟨_,t.paid l,d.lower k⟩

def Eliminate (o : OrderD) := ∀ x, cap ≤ x → x < target →
  ∃ Q : Declared.Order, Q.otp = x ∧ RealSource Q ∧ ∃ F, Essential Q F ∧
    ∃ D L, Unbounded Q D ∧ (∀ m, width Q m ≤ L m) ∧ ¬Recurring o Q F D L

theorem eliminate : Cofinal o ↔ Eliminate o := by
  constructor
  · intro h x l k
    obtain ⟨Q,e,p,n,t⟩ := criterion.mp h x l k
    obtain ⟨F,_,_,a,_⟩ := p.2
    refine ⟨Q,e,p,F,a,_,width Q,R5KFairBoundary.original Q,fun _ => le_rfl,?_⟩
    intro r
    obtain ⟨i,c⟩ := r.paid n
    exact t i c
  intro h
  by_contra bad
  obtain ⟨μ,ν,a⟩ := obstruction bad
  obtain ⟨Q,e,_,F,_,D,L,co,b,t⟩ := h _ a.bounds.1 a.bounds.2.1
  exact t (a.recurring e.ge F co L b)

theorem compare (ac : Acc BTBMS.Std.lt tip) (h : Eliminate (order ac)) : target < rho ac :=
  strict ac (eliminate.mpr h)

#print axioms criterion
#print axioms eliminate
#print axioms compare
end R5KFixedTests
