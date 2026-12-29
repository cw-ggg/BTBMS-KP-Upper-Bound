import R5KCriticalSite

/-! 临界型上的三个相邻预算和真实分离地址。 -/
set_option autoImplicit false
noncomputable section
namespace R5KCritical
open R5KWorlds R5KFairCompile R5KFairAudit R5KFairSimultaneous R5KFairBoundary R5KLogic
open R5KFairRepair (Pinned Split original)
open R5KFairOneTest (price Trial trial_iff)
open R5KFairLevels (O)
open R5KFairMobilePairs (U)
open OneY.PairPTO.ACA.Second R4Logic OmegaY.PTO.Gap Ordinal
open OmegaY.PTO.Gap.Thin GapStudy.Separation
variable {o : OrderD} {Q : Declared.Order} {μ ξ ν : ℕ → O} {F : Set Formula}
  {d : Tree F false true [goal Q]} {i m n L : ℕ} {s : Site} {η : ℕ → U} {p : Formula} {x : U}

/-- 两个分支族各用本侧本档的全部阈值。 -/
def Test (o : OrderD) (d : Tree F false true [goal Q]) (s : Site) (η : ℕ → U)
    (i n L : ℕ) (ξ ν : ℕ → O) :=
  Three o d s η i L (15+n) (ξ (n+2)) (ξ (n+1)) ∧
  Keys.Three o Q i (15+n) (ν (n+2)) (ν (n+1))

theorem test_iff (a : Split o μ ξ ν) (pin : Pinned d s η p x)
    (ht : d.height+1 < m) (cut : d.cuts < m) (b : width Q (m+2) ≤ L)
    (eq : price m L = 15+n) : Test o d s η i n L ξ ν ↔ μ (n+2) ≤ rank Q i := by
  have cap : 16 ≤ 15+n := by unfold price bank fuel at eq; unfold width at b; omega
  have w : width Q m ≤ L := by unfold width at *; omega
  rw [Test,three_iff pin ht cut w eq (α:=ξ (n+2)) (β:=ξ (n+1))
    (fun P j => (a.old.law (n+2) P j).mp) (fun P j => (a.old.law (n+1) P j).mp),
    Keys.three_iff cap (α:=ν (n+2)) (β:=ν (n+1))
      (fun P j => (a.keys.law (n+2) P j).mp) (fun P j => (a.keys.law (n+1) P j).mp),
    ← a.both.law,PairAt,and_comm]
  rfl

/-- 补域点的秩有限，沿用 TwoPricesPeak.high_original 的归纳。 -/
theorem originalAt (h : omega0 ≤ rank Q i) : i ∈ R5KFairRepair.original Q := by
  letI := Q.full.wo
  have aux (j : ℕ) (out : j ∉ R5KFairRepair.original Q) : rank Q j ≤ (j : O) := by
    induction j using Q.full.wo.wf.induction with
    | h j ih =>
      by_contra! l
      obtain ⟨y,t,e⟩ := predecessor Q l
      obtain ⟨u,v⟩ := (Declared.outside out).mp t
      rw [OneY.PairPTO.ACA.standard_less] at v
      exact ((ih y t u).trans_lt (Nat.cast_lt.mpr v)).ne e
  exact of_not_not fun out => (natCast_lt_omega0 i).not_ge (h.trans (aux i out))

theorem trial (a : Split o μ ξ ν) (ht : d.height+1 < m) (cut : d.cuts < m)
    (b : width Q (m+2) ≤ L) (eq : price m L = 15+n) (k : ℕ) (l : k ≤ 2) :
    Trial o d i (m+k) L ↔ μ (n+k) ≤ rank Q i := by
  have e : price (m+k) L = 15+(n+k) := by unfold price bank fuel at *; omega
  rw [trial_iff ⟨by omega,by omega⟩ (by unfold width at *; omega),e,a.both.law]

theorem critical (h : ¬OneTest o) :
    ∃ μ ξ ν, Boundary o μ ∧ Split o μ ξ ν ∧ (∀ n ≥ 6, μ n ^ omega0 ≤ μ (n+1)) ∧
    ∃ γ : O, Order.IsSuccLimit γ ∧ R5KFairOverflow.Deep.cap ≤ γ ∧ peak μ = omega0 ^ (omega0 ^ γ) ∧
    ∃ Q : Declared.Order, Q.otp = peak μ ∧ Candidate o Q ∧
    ∃ F, Essential Q F ∧ ∀ d : Tree F false true [goal Q], ∃ s η p x, Pinned d s η p x ∧
      ∀ m L n, d.height+1 < m → d.cuts < m → width Q (m+2) ≤ L → price m L = 15+n →
        (∀ k ≤ 2, ∀ i, Trial o d i (m+k) L ↔ μ (n+k) ≤ rank Q i) ∧
        (∀ i, Test o d s η i n L ξ ν ↔ μ (n+2) ≤ rank Q i) ∧
        (∃ i ∈ R5KFairRepair.original Q, rank Q i = μ (n+2) ∧ Test o d s η i n L ξ ν ∧
          ∀ k ≤ 2, Trial o d i (m+k) L ∧ ¬Rebut o d i (m+k) L) := by
  obtain ⟨μ,a⟩ := obstruction (oneTest_iff.not.mpr h)
  obtain ⟨γ,l,t,e⟩ := criticalShape a
  obtain ⟨Q,b,r⟩ := spectrum a.low
  obtain ⟨ξ,ν,c⟩ := R5KFairRepair.split_prices a.toPrices ((a.toPrices.lasts Q).mpr r.ge)
  obtain ⟨F,j⟩ := source b
  refine ⟨μ,ξ,ν,a,c,fun _ => jump a,γ,l,t,e,Q,r,candidate a b r,F,j,fun d => ?_⟩
  obtain ⟨s,η,p,x,pin⟩ := R5KFairRepair.pinned o j d
  refine ⟨s,η,p,x,pin,?_⟩
  intro m L n ht cut bud eq
  letI := Q.full.wo
  obtain ⟨i,ri⟩ := typein_surj Q.full.lt (((a.toPrices.strict (n+2)).trans_eq r.symm).trans_le Q.bound)
  have big : omega0 ≤ μ (n+2) := by
    have one : 1 ≤ μ (n+1) := by
      rw [← show Order.succ (0 : O) = 1 from zero_add _]; exact Order.succ_le_iff.mpr (a.pos _)
    have step := R5KFairOneTest.gap a (n+1) 1
    rw [Nat.cast_one,opow_one] at step
    exact (show omega0 ≤ μ (n+1) * omega0 by simpa using mul_le_mul_left one omega0).trans step
  refine ⟨fun k lt _ => trial c ht cut bud eq k lt,fun _ => test_iff c pin ht cut bud eq,
    i,originalAt (big.trans_eq ri.symm),ri,(test_iff c pin ht cut bud eq).mpr ri.ge,?_⟩
  intro k lt
  have u := (trial (i:=i) c ht cut bud eq k lt).mpr
    (((R5KFairOneTest.strictMono a).monotone (by omega)).trans_eq ri.symm)
  exact ⟨u,u.fails⟩
end R5KCritical
