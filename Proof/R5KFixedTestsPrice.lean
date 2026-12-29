import R5KFixedTestsReach

/-! 沿用 R5KFairBoundaryPrice 的最小秩法。用动态切片取整段，
由 Fixed.scale 得到 ζ₀ 的有限幂跳跃。 -/
set_option autoImplicit false
noncomputable section
namespace R5KFixedTests
open R5KLowerGap R5KWorlds Ordinal OmegaY.PTO.Gap R5KVarySeed.Game
open R5KFairCompile (OrderD Inc)
open R5KFairBoundary (peak)
open R5KLowerRestart.FairRun (graph)
open R5KVarySeed.Fixed (cap)
open R5KVarySeed.Strip (zeta omegaZeta)
variable {o : OrderD} {P Q : Declared.Order} {i n : ℕ} {α β : O} {μ : ℕ → O}

def Floor (o : OrderD) (n : ℕ) (α : O) := ∀ ⦃P i⦄, Dynamic o n P i → α ≤ rank P i

theorem gain (a : Floor o n α) (cap : 15 ≤ n) (host : α ≤ P.full.otp) :
    Force (J (n+2)) α := by
  refine ⟨rung (by omega),?_⟩
  intro B o' ρ Q S d earn i bad
  letI := Q.full.wo
  letI := P.full.wo
  have lo := earn i (reset bad (rung (n:=n+1) (by omega)) (prices (by omega)) 0)
  by_contra! lt
  have small : rank Q i - d < α := by
    apply (isNormal_add_right d).strictMono.lt_iff_lt.mp
    rwa [Ordinal.add_sub_cancel_of_le lo]
  obtain ⟨j,e⟩ := typein_surj P.full.lt (small.trans_le host)
  change rank P j = _ at e
  obtain ⟨s,mi,le,dom⟩ := R5KFairSpan.segment i lo e.ge
  have no : ¬Dynamic o' n P (s.map i) := fun c => small.not_ge ((a c).trans (le.trans_eq e))
  have two := reset bad (rung (n:=n+1) (by omega)) (prices (by omega)) 2
  obtain ⟨z,y,mz,l,nm,t⟩ := slice s mi (by omega) no two
  exact nm ((dom y).mpr ⟨earn _ t,((typein_lt_typein Q.full.lt).mpr l).le.trans
    ((dom z).mp mz).2⟩)

structure Prices (o : OrderD) (μ : ℕ → O) : Prop where
  law : ∀ n P i, Dynamic o (15+n) P i ↔ μ n ≤ rank P i
  pos : ∀ n, 0 < μ n
  jump : ∀ n k : ℕ, μ n * power k ≤ μ (n+2+k)

theorem pricesExist (h : ∀ n, ∃ i, Dynamic o n P i) : ∃ μ, Prices o μ := by
  letI := P.full.wo
  have first (n : ℕ) : ∃ i, Dynamic o (15+n) P i ∧
      ∀ ⦃Q j⦄, Dynamic o (15+n) Q j → rank P i ≤ rank Q j := by
    obtain ⟨i,a,b⟩ := P.full.wo.wf.has_min {i | Dynamic o (15+n) P i} (h _)
    refine ⟨i,a,?_⟩
    intro Q j c
    by_contra! l
    obtain ⟨z,k,e⟩ := predecessor P l
    exact b z (c.above e.ge) k
  choose f g using first
  let μ := fun n => rank P (f n)
  have pos (n : ℕ) : 0 < μ n :=
    one_pos.trans_le (floor one ((g n).1.lower (by omega)))
  refine ⟨μ,fun n Q i => ⟨fun a => (g n).2 a,fun l => (g n).1.above l⟩,pos,?_⟩
  intro n k
  have low : μ n ≤ P.full.otp := (typein_lt_type P.full.lt (f n)).le
  exact floor (scale (gain (o:=o) (n:=15+n) (g n).2 (by omega) low) (pos n) k)
    ((g (n+2+k)).1.lower (by omega))

namespace Prices
variable (a : Prices o μ)
include a

theorem strict (n : ℕ) : μ n < peak μ := by
  have h := (isNormal_mul_right (a.pos n)).strictMono R5KVarySeed.Fixed.large
  rw [mul_one,← first] at h
  exact h.trans_le ((a.jump n 1).trans (Ordinal.le_iSup μ _))

theorem growth (l : α < peak μ) : α * cap ≤ peak μ := by
  obtain ⟨n,k⟩ := Ordinal.lt_iSup_iff.mp l
  refine (mul_le_mul_left k.le _).trans ?_
  by_contra! b
  have norm := (isNormal_mul_right (a.pos n)).comp (isNormal_opow R5KVarySeed.Fixed.large)
  obtain ⟨j,m,e⟩ := (norm.lt_iff_exists_lt isSuccLimit_omega0).mp b
  obtain ⟨p,rfl⟩ := lt_omega0.mp m
  exact e.not_ge ((a.jump n p).trans (Ordinal.le_iSup μ _))

theorem bottom : (cap : O) ≤ peak μ := by
  have one : (1 : O) ≤ μ 0 := by
    rw [← show Order.succ (0 : O) = 1 from zero_add _]
    exact Order.succ_le_iff.mpr (a.pos 0)
  simpa using a.growth (one.trans_lt (a.strict 0))

theorem principal : IsPrincipal (· + ·) (peak μ) := by
  intro x y l k
  obtain ⟨n,t⟩ := Ordinal.lt_iSup_iff.mp (max_lt l k)
  have le := add_le_add ((max_lt_iff.mp t).1.le) ((max_lt_iff.mp t).2.le)
  rw [← Ordinal.mul_two] at le
  have small : (2 : O) < cap := by simpa using (natCast_lt_omega0 2).trans (omegaZeta.trans zetaCap)
  exact (le.trans_lt ((isNormal_mul_right (a.pos n)).strictMono small)).trans_le (a.growth (a.strict n))

theorem factor {b : O} (hb : 0 < b) (bound : omega0 ^ b ≤ peak μ)
    (growth : ∀ x < peak μ, x * omega0 ^ b ≤ peak μ) :
    ∃ ξ : O, 0 < ξ ∧ peak μ = omega0 ^ (b * ξ) := by
  have pos := (omegaZeta.trans zetaCap).trans_le a.bottom
  obtain hz|⟨γ,e⟩ := isPrincipal_add_iff_zero_or_omega0_opow.mp a.principal
  · exact ((omega0_pos.trans pos).ne' hz).elim
  change omega0 ^ γ = peak μ at e
  have low : b ≤ γ := (opow_le_opow_iff_right one_lt_omega0).mp (bound.trans_eq e.symm)
  have step (x : O) (h : x < γ) : x + b ≤ γ := by
    apply (opow_le_opow_iff_right one_lt_omega0).mp
    rw [opow_add]
    exact (growth _ (((isNormal_opow one_lt_omega0).strictMono h).trans_eq e)).trans_eq e.symm
  have eq : b * (γ / b) = γ := by
    apply (Ordinal.mul_div_le ..).eq_of_not_lt
    intro l
    have k := add_lt_add_right (Ordinal.mod_lt γ hb.ne') (b * (γ / b))
    rw [Ordinal.div_add_mod] at k
    exact k.not_ge (step _ l)
  refine ⟨γ / b,?_,by rw [eq,e]⟩
  by_contra! h
  rw [nonpos_iff_eq_zero.mp h,mul_zero] at eq
  exact (hb.trans_le low).ne eq

theorem shape : ∃ ξ : O, 0 < ξ ∧ peak μ = cap ^ ξ := by
  have e : omega0 ^ (zeta * omega0) = cap := by rw [opow_mul,R5KVarySeed.Fixed.fixed]; rfl
  obtain ⟨ξ,p,h⟩ := a.factor (mul_pos (omega0_pos.trans omegaZeta) omega0_pos)
    (e.le.trans a.bottom) (by rw [e]; exact fun _ => a.growth)
  exact ⟨ξ,p,by rw [h,opow_mul,e]⟩

theorem all (Q : Declared.Order) (i : ℕ) : (∀ n, Dynamic o n Q i) ↔ peak μ ≤ rank Q i := by
  constructor
  · exact fun h => Ordinal.iSup_le fun n => (a.law n Q i).mp (h _)
  exact fun l n => ((a.law n Q i).mpr ((a.strict n).le.trans l)).lower (by omega)

theorem pad (h : Q.otp < peak μ) : Q.full.otp < peak μ :=
  (R5KFairLevels.padding Q).trans_lt (a.principal ((omegaZeta.trans zetaCap).trans_le a.bottom) h)

theorem atPeak (e : Q.otp = peak μ) : Q.full.otp = peak μ := by
  have l := R5KFairLevels.padding Q
  rw [e,a.principal.add_eq_right ((omegaZeta.trans zetaCap).trans_le a.bottom)] at l
  exact l.antisymm (e.ge.trans Q.bound)

theorem below (l : Q.otp < peak μ) : graph.Script o Q := by
  obtain ⟨n,k⟩ := Ordinal.lt_iSup_iff.mp (a.pad l)
  have f : Floor o (15+n) Q.full.otp := fun {_ _} h => k.le.trans ((a.law n _ _).mp h)
  exact scriptAt (gain f (by omega) (P:=Q) le_rfl) le_rfl o

end Prices
#print axioms Prices.shape
#print axioms pricesExist
end R5KFixedTests
