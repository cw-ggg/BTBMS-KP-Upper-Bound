import R5KFairSpanGain

/-! A common threshold, independent of the program and its tree, whenever
cores of unbounded price exist for at least one program. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairSpan
open R5KLowerGap R5KFairCompile R5KFairAudit R5KWorlds R5KLogic
open R5KLowerRestart.FairRun (graph)
open R5KFairLevels (O)
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic Ordinal
variable {Q P : Declared.Order} {i j n k : ℕ} {o : OrderD}

def Persistent (o : OrderD) (Q : Declared.Order) := ∀ n, ∃ i, Charged o n Q i

structure Threshold (o : OrderD) (μ : ℕ → O) : Prop where
  law : ∀ n P j, Charged o (15+n) P j ↔ μ n ≤ rank P j
  pos : ∀ n, 0 < μ n
  jump : ∀ n k : ℕ, μ n * omega0 ^ (k : O) ≤ μ (n+2+k)

theorem threshold (h : Persistent o Q) : ∃ μ, Threshold o μ := by
  letI := Q.full.wo
  have first (n : ℕ) : ∃ i, Charged o (15+n) Q i ∧ Floor o (15+n) (rank Q i) := by
    let A := {i | Charged o (15+n) Q i}
    obtain ⟨i,a,b⟩ := Q.full.wo.wf.has_min A (h (15+n))
    refine ⟨i,a,?_⟩
    intro P j c
    by_contra! l
    obtain ⟨z,k,e⟩ := predecessor Q l
    exact b z (c.above e.ge) k
  choose f g using first
  let μ := fun n => rank Q (f n)
  have pos (n : ℕ) : 0 < μ n :=
    one_pos.trans_le ((Gain.one o).floor ((g n).1.lower (by omega)))
  refine ⟨μ,fun n P j => ⟨fun a => (g n).2 a,fun l => (g n).1.above l⟩,pos,?_⟩
  intro n k
  have r := (g n).2.gain (P:=Q) (by omega) (typein_lt_type Q.full.lt (f n)).le
  exact (r.iter (pos n) k).floor ((g (n+2+k)).1.lower (by omega))

namespace Threshold
variable {μ : ℕ → O} (u : Threshold o μ)
include u

theorem strict (n : ℕ) : μ n < ⨆ i, μ i := by
  have l := (isNormal_mul_right (u.pos n)).strictMono one_lt_omega0
  have lt : μ n < μ n * omega0 ^ ((1 : ℕ) : O) := by simpa using l
  exact lt.trans_le ((u.jump n 1).trans (Ordinal.le_iSup μ _))

theorem growth {α : O} (l : α < ⨆ i, μ i) : α * omega0 ^ omega0 ≤ ⨆ i, μ i := by
  obtain ⟨n,k⟩ := Ordinal.lt_iSup_iff.mp l
  refine (mul_le_mul_left k.le _).trans ?_
  by_contra! b
  have norm := (isNormal_mul_right (u.pos n)).comp (isNormal_opow one_lt_omega0)
  obtain ⟨j,m,e⟩ := (norm.lt_iff_exists_lt isSuccLimit_omega0).mp b
  obtain ⟨p,rfl⟩ := lt_omega0.mp m
  exact e.not_ge ((u.jump n p).trans (Ordinal.le_iSup μ _))

theorem bottom : omega0 ^ omega0 ≤ ⨆ i, μ i := by
  have one : (1 : O) ≤ μ 0 := by
    rw [← show Order.succ (0 : O) = 1 from zero_add _]
    exact Order.succ_le_iff.mpr (u.pos 0)
  simpa using u.growth (one.trans_lt (u.strict 0))

theorem persistent (P : Declared.Order) : Persistent o P ↔ (⨆ i, μ i) ≤ P.full.otp := by
  letI := P.full.wo
  constructor
  · intro h
    apply Ordinal.iSup_le
    intro n
    obtain ⟨j,a⟩ := h (15+n)
    exact ((u.law n P j).mp a).trans (typein_lt_type P.full.lt j).le
  intro h n
  obtain ⟨j,e⟩ := typein_surj P.full.lt ((u.strict n).trans_le h)
  exact ⟨j,((u.law n P j).mpr e.ge).lower (by omega)⟩

theorem below (l : P.full.otp < ⨆ i, μ i) : graph.Script o P := by
  by_contra no
  exact l.not_ge ((u.persistent P).mp (charged no))

theorem atomic {F : Set Formula} (d : Tree F false true [goal P]) {m : ℕ}
    (ht : d.height+1 < m) (cut : d.cuts < m) (C : Body) :
    (∀ L ≥ width P m, Atomic C o P F L) ↔ (⨆ i, μ i) ≤ P.full.otp := by
  rw [← u.persistent P]
  constructor
  · intro h k
    obtain ⟨ρ,i,w,_,c,p,_⟩ := h (width P m + k) (by omega)
    have z := switch emptyB c
    exact ⟨i,ρ,w,⟨z.lose,le_rfl,z.num,z.bad⟩,p.lower (by unfold bank; omega)⟩
  intro h L len
  obtain ⟨i,c⟩ := h (bank L (fuel L m))
  obtain ⟨_,_,_,a⟩ := (tested d ht cut len le_rfl).mpr c
  exact forget (a C).2

#print axioms persistent
#print axioms atomic
end Threshold
end R5KFairSpan
