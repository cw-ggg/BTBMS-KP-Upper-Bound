import R5KFairBoundaryPrice

/-! The cutoff is a limit already on declared types. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairBoundary
open R5KLowerGap R5KWorlds R5KFairCheckpoint Ordinal OmegaY.PTO.Gap
open R5KFairLevels (O)
open R5KFairCompile (OrderD Inc)
open R5KLowerRestart.FairRun (graph)
variable {o : OrderD} {P Q : Declared.Order} {i n : ℕ} {α β δ : O} {μ : ℕ → O}

abbrev peak (μ : ℕ → O) := ⨆ n, μ n

theorem mass_big : omega0 < (mass : O) := by
  simpa using (isNormal_opow one_lt_omega0).strictMono one_lt_omega0

theorem upper_big : (mass : O) < upper :=
  (R5KFairLevels.higher.trans R5KFairSpan.higher).trans larger

namespace Prices
variable (a : Prices o μ)
include a

theorem strict (n : ℕ) : μ n < peak μ := by
  have h := (isNormal_mul_right (a.pos n)).strictMono one_lt_omega0
  have l : μ n < μ n * omega0 ^ ((1 : ℕ) : O) := by simpa using h
  exact l.trans_le ((a.jump n 1).trans (Ordinal.le_iSup μ _))

theorem growth (l : α < peak μ) : α * mass ≤ peak μ := by
  obtain ⟨n,k⟩ := Ordinal.lt_iSup_iff.mp l
  refine (mul_le_mul_left k.le _).trans ?_
  by_contra! b
  have norm := (isNormal_mul_right (a.pos n)).comp (isNormal_opow one_lt_omega0)
  obtain ⟨j,m,e⟩ := (norm.lt_iff_exists_lt isSuccLimit_omega0).mp b
  obtain ⟨p,rfl⟩ := lt_omega0.mp m
  exact e.not_ge ((a.jump n p).trans (Ordinal.le_iSup μ _))

theorem bottom : (mass : O) ≤ peak μ := by
  have one : (1 : O) ≤ μ 0 := by
    rw [← show Order.succ (0 : O) = 1 from zero_add _]
    exact Order.succ_le_iff.mpr (a.pos 0)
  simpa using a.growth (one.trans_lt (a.strict 0))

theorem principal : IsPrincipal (· + ·) (peak μ) := by
  intro x y l k
  obtain ⟨n,t⟩ := Ordinal.lt_iSup_iff.mp (max_lt l k)
  have le := add_le_add ((max_lt_iff.mp t).1.le) ((max_lt_iff.mp t).2.le)
  rw [← Ordinal.mul_two] at le
  have small : (2 : O) < mass := by simpa using (natCast_lt_omega0 2).trans mass_big
  exact (le.trans_lt ((isNormal_mul_right (a.pos n)).strictMono small)).trans_le (a.growth (a.strict n))

theorem factor {b : O} (hb : 0 < b) (bound : omega0 ^ b ≤ peak μ)
    (growth : ∀ x < peak μ, x * omega0 ^ b ≤ peak μ) :
    ∃ ξ : O, 0 < ξ ∧ peak μ = omega0 ^ (b * ξ) := by
  have pos := mass_big.trans_le a.bottom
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

theorem shape : ∃ ξ : O, 0 < ξ ∧ peak μ = omega0 ^ (omega0 * ξ) :=
  a.factor omega0_pos a.bottom (fun _ => a.growth)

theorem both (Q : Declared.Order) (i : ℕ) : Both o Q i ↔ peak μ ≤ rank Q i := by
  constructor
  · exact fun h => Ordinal.iSup_le fun n => (a.law n Q i).mp (h _)
  exact fun l n => ((a.law n Q i).mpr ((a.strict n).le.trans l)).lower (by omega)

theorem pad (h : Q.otp < peak μ) : Q.full.otp < peak μ :=
  (R5KFairLevels.padding Q).trans_lt (a.principal (mass_big.trans_le a.bottom) h)

theorem atPeak (e : Q.otp = peak μ) : Q.full.otp = peak μ := by
  have l := R5KFairLevels.padding Q
  rw [e,a.principal.add_eq_right (mass_big.trans_le a.bottom)] at l
  exact l.antisymm (e.ge.trans Q.bound)

theorem lasts (Q : Declared.Order) : Lasts o Q ↔ peak μ ≤ Q.otp := by
  letI := Q.full.wo
  constructor
  · intro h
    by_contra! l
    apply (a.pad l).not_ge
    apply Ordinal.iSup_le
    intro n
    obtain ⟨i,c⟩ := h (15+n)
    exact ((a.law n Q i).mp c).trans (typein_lt_type Q.full.lt i).le
  intro h n
  obtain ⟨j,e⟩ := typein_surj Q.full.lt ((a.strict n).trans_le (h.trans Q.bound))
  exact ⟨j,((a.law n Q j).mpr e.ge).lower (by omega)⟩

theorem below (l : Q.otp < peak μ) : graph.Script o Q := by
  letI := Q.full.wo
  obtain ⟨n,k⟩ := Ordinal.lt_iSup_iff.mp (a.pad l)
  rcases splitFloor (o:=o) (n:=15+n) (α:=Q.full.otp)
    (fun P i h => k.le.trans ((a.law n P i).mp h)) with t|t
  · exact R5KFairLevels.scriptAt (gain t (by omega) (P:=Q) le_rfl) le_rfl o
  exact t.script le_rfl
end Prices

structure Boundary (o : OrderD) (μ : ℕ → O) : Prop extends Prices o μ where
  low : peak μ < target
  high : upper ≤ peak μ
  top : peak μ ≤ Inc o graph.a
  reached : ∀ x, Reached o x ↔ x < peak μ

theorem obstruction (h : ¬Cofinal o) : ∃ μ, Boundary o μ := by
  obtain ⟨δ,sm,hi,top,law,reached,_⟩ := boundary h
  obtain ⟨P,i,_,e⟩ := sourceAt sm
  have b := (law P i).mpr e.ge
  obtain ⟨μ,a⟩ := pricesExist (o:=o) (P:=P) fun n => ⟨i,b n⟩
  have l := ((a.both P i).mp b).trans_eq e
  obtain ⟨Q,j,_,f⟩ := sourceAt (l.trans_lt sm)
  have eq := l.antisymm (((law Q j).mp ((a.both Q j).mpr f.ge)).trans_eq f)
  refine ⟨μ,a,eq.trans_lt sm,hi.trans_eq eq.symm,eq.trans_le top,fun x => ?_⟩
  rw [eq]
  exact ⟨fun r => lt_of_not_ge (fun k => excludes r (e.trans_le k) b),
    fun k => (reached x (k.trans sm)).mpr k⟩

#print axioms Prices.shape
#print axioms Prices.lasts
#print axioms obstruction
end R5KFairBoundary
