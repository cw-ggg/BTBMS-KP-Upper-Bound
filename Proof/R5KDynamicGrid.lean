import R5KDynamicGridFlex

/-! 三方失败时的临界形状。动态侧可除尽一个整段，原两方侧只用自身的 ω 幂闭包。 -/
set_option autoImplicit false
noncomputable section
namespace R5KDynamicGrid
open R5KLowerGap R5KWorlds R5KVarySeed.Game R5KFixedTests
open R5KFairCompile (OrderD)
open R5KNextFixed (Z fixed)
open R5KNextFixed.Trace (singleValue bound)
open R5KFairCheckpoint (target)
open R5KFairBoundary (peak PairAt)
open R5KIndexedHost (RealSource)
open R5KLowerRestart.FairRun (order)
open OmegaY.PTO.Gap Ordinal
variable {o : OrderD} {α β γ : O} {μ ν : ℕ → O}

def tower (γ : O) := omega0 ^ (omega0 ^ γ)

theorem normal : Order.IsNormal tower :=
  (isNormal_opow one_lt_omega0).comp (isNormal_opow one_lt_omega0)

theorem base : tower bound = bound := by rw [tower,bound,fixed,fixed]

theorem baseLarge : omega0 < bound :=
  (R5KVarySeed.Strip.large _).trans_eq (R5KNextFixed.fixedZ _)

theorem big : Z 4 < bound := by
    apply R5KNextFixed.normalZ.strictMono
    have l : (4 : O) < omega0 := by simpa using natCast_lt_omega0 4
    exact (l.trans_le ((R5KFairSpan.continuous 3).strictMono.id_le _)).trans_le le_add_self

theorem towerPow (x : O) : tower (x + bound) = tower x ^ bound := by
  unfold tower
  rw [opow_add,opow_mul,bound,fixed]

theorem dynClosed (a : Boundary o μ ν) : ∀ x < peak ν, x ^ omega0 < peak ν := by
  intro x h
  obtain ⟨k,z⟩ := Ordinal.lt_iSup_iff.mp h
  have l := z.trans_le (mono a (Nat.le_add_right k 2))
  have b : omega0 < singleValue := (R5KVarySeed.Strip.large _).trans_eq (R5KNextFixed.fixedZ _)
  exact ((opow_le_opow_left _ l.le).trans (opow_le_opow_right
    (a.dyn.pos _) b.le)).trans_lt ((jump a (n:=k+2) (by omega)).trans_lt (a.dyn.strict _))

/-- 动态临界的双重指数中，内层指数没有小于 B 的非零余段。 -/
theorem dynShape (a : Boundary o μ ν) : ∃ ξ : O, 0 < ξ ∧ peak ν = tower (bound * ξ) := by
  obtain ⟨γ,_,e⟩ := R5KCritical.shape (baseLarge.trans_le (above a)) (dynClosed a)
  change peak ν = tower γ at e
  have lo := normal.strictMono.le_iff_le.mp (base.le.trans ((above a).trans_eq e))
  have p := omega0_pos.trans baseLarge
  have eq : bound * (γ / bound) = γ := by
    apply (Ordinal.mul_div_le ..).eq_of_not_lt
    intro l
    have t := add_lt_add_right (Ordinal.mod_lt γ p.ne') (bound * (γ / bound))
    rw [Ordinal.div_add_mod] at t
    apply (normal.strictMono t).not_ge
    rw [towerPow,← e]
    exact growth a ((normal.strictMono l).trans_eq e.symm)
  refine ⟨γ / bound,?_,by rw [eq,e]⟩
  by_contra! z
  rw [nonpos_iff_eq_zero.mp z,mul_zero] at eq
  exact (p.trans_le lo).ne eq

theorem jointClosed (a : Boundary o μ ν) : ∀ x < delta μ ν, x ^ omega0 < delta μ ν := by
  intro x h
  rcases lt_max_iff.mp h with l|l
  · exact (R5KCritical.closed a.pair _ l).trans_le (le_max_left ..)
  exact (dynClosed a _ l).trans_le (le_max_right ..)

def Candidate (x : O) := ∃ γ : O, bound ≤ γ ∧ Order.IsSuccLimit γ ∧ x = tower γ

theorem jointShape (a : Boundary o μ ν) : Candidate (delta μ ν) := by
  have b := (above a).trans (le_max_right (peak μ) _)
  obtain ⟨γ,t,e⟩ := R5KCritical.shape (baseLarge.trans_le b) (jointClosed a)
  exact ⟨γ,normal.strictMono.le_iff_le.mp (base.le.trans (b.trans_eq e)),t,e⟩

/-- 失败见证的程序和每个档位的最小共同秩。 -/
theorem joint (bad : ¬Cofinal o) : ∃ μ ν, Boundary o μ ν ∧
    Z 4 < bound ∧ bound ≤ delta μ ν ∧ delta μ ν < target ∧
    (∀ x, Joint o x ↔ x < delta μ ν) ∧ Candidate (delta μ ν) ∧
    (∃ ξ : O, 0 < ξ ∧ peak ν = tower (bound * ξ)) ∧
    (∀ m n : ℕ, 2 ≤ m → m < n → ν m * ν n = ν n) ∧
    (∀ n : ℕ, 2 ≤ n → ν n ^ singleValue ≤ ν (n+1)) ∧
    ∃ Q : Declared.Order, Q.otp = delta μ ν ∧ Q.full.otp = delta μ ν ∧ RealSource Q ∧
      (∀ i, ¬Triple o Q i) ∧ ∀ n, ∃ i, rank Q i = max (μ n) (ν n) ∧
        PairAt o (15+n) Q i ∧ Dynamic o (15+n) Q i := by
  obtain ⟨μ,ν,a⟩ := obstruction bad
  obtain ⟨Q,e,g,r,_,no⟩ := a.witness
  letI := Q.full.wo
  refine ⟨μ,ν,a,big,(above a).trans (le_max_right ..),a.bounds.2.1,a.joint,jointShape a,
    dynShape a,fun _ _ => fixedPrice a,fun _ => jump a,Q,e,g,r,no,fun n => ?_⟩
  have l : max (μ n) (ν n) < delta μ ν := max_lt
    ((a.pair.toPrices.strict n).trans_le (le_max_left ..)) ((a.dyn.strict n).trans_le (le_max_right ..))
  obtain ⟨i,t⟩ := typein_surj Q.full.lt (l.trans_eq g.symm)
  exact ⟨i,t,(a.stage n Q i).mpr t.ge⟩

/-- 只须在候选临界处找一个真源和一个统一排除档位。 -/
def Criterion (o : OrderD) := ∀ x, Candidate x → x < target →
  ∃ Q : Declared.Order, Q.otp = x ∧ RealSource Q ∧
    ∃ n, ∀ j, ¬(PairAt o n Q j ∧ Dynamic o n Q j)

theorem criterion : Cofinal o ↔ Criterion o := by
  constructor
  · rintro h x ⟨γ,l,_,rfl⟩ k
    have b : bound ≤ tower γ := base.ge.trans (normal.strictMono.monotone l)
    exact Next.criterion.mp h _ (big.le.trans b) k
  intro h
  by_contra bad
  obtain ⟨μ,ν,a⟩ := obstruction bad
  obtain ⟨Q,e,_,n,t⟩ := h _ (jointShape a) a.bounds.2.1
  obtain ⟨i,c⟩ := (a.lasts Q).mpr e.ge n
  exact t i c

theorem compare (ac : Acc BTBMS.Std.lt tip) (h : Criterion (order ac)) : target < rho ac :=
  strict ac (criterion.mpr h)

#print axioms joint
#print axioms criterion
#print axioms compare
end R5KDynamicGrid
