import R5KFixedTestsLaunch
set_option autoImplicit false
noncomputable section
namespace R5KFixedTests
open Ordinal OmegaY.PTO.Gap R5KVarySeed.Game
open R5KVarySeed hiding cap
open R5KVarySeed.Strip (zeta omegaZeta)
open R5KVarySeed.Fixed (cap)
open R5KLowerGap (J top)
open R5KWorlds (rank)
open R5KFairCompile (OrderD)
open R5KFairBoundary (Dom rel)
open R5KLowerRestart.FairRun (graph)
open R5KIndexedHost (RealSource highInterval lowerZeta zetaPowLt omegaLt belowK)
open R5KFairCheckpoint (upper target)
open OneY.PairPTO (alpha)
open OneY.PairPTO.ACA (standard)
variable {o : OrderD} {P Q : Declared.Order} {i n : ℕ} {x : O}

def power (n : ℕ) : O := zeta ^ (n : O)

theorem sameZeta : zeta = R5KIndexedHost.zeta := rfl

theorem increasing : StrictMono power := fun _ _ h =>
  (isNormal_opow Fixed.large).strictMono (Nat.cast_lt.mpr h)

theorem small (n : ℕ) : power n < cap :=
  (isNormal_opow Fixed.large).strictMono (natCast_lt_omega0 n)

theorem first : power 1 = zeta := by simp [power]

theorem zetaCap : zeta < cap := first.symm.trans_lt (small 1)

theorem range : R5KNextHead.bound < zeta ∧ zeta < cap ∧ cap < alpha ∧ alpha < target :=
  ⟨R5KIndexedHost.nextZeta,zetaCap,zetaPowLt omegaLt,belowK⟩

theorem excludes (h : rank P i < power n) : ¬Dynamic o (15+n) P i :=
  fun d => h.not_ge (floor (Fixed.stages n) d)

theorem uniform (o : OrderD) (h : Q.full.otp ≤ power n) :
    (∀ j, ¬Dynamic o (15+n) Q j) ∧ graph.Script o Q := by
  letI := Q.full.wo
  exact ⟨fun j => excludes ((typein_lt_type Q.full.lt j).trans_le h),
    Game.scriptAt (Fixed.stages n) h o⟩

structure Cut (P Q : Declared.Order) (i : Dom P) (x : O) : Prop where
  atDom : @typein _ (rel P) P.wo i = x
  atFull : rank P i.val = x
  relation : Q.rel = P.rel
  original : Q.otp = x
  full : Q.full.otp = x
  source : RealSource Q
  outside : ¬R5KFairSpan.Ceiling.Covered Q
  domain : ∀ j, Descent.inside standard Q.dom j ↔
    Descent.inside standard P.dom j ∧ standard P.rel j i.val
  points : ∀ y < x, ∃ j, rank Q j = y

def Host (P : Declared.Order) := P.otp = alpha ∧ P.full.otp = alpha ∧ RealSource P ∧
  ∀ x, upper ≤ x → x < alpha → ∃ i Q, Cut P Q i x

theorem host : ∃ P, Host P := by
  obtain ⟨P,e,f,t,h⟩ := highInterval
  refine ⟨P,e,f,t,fun x l u => ?_⟩
  obtain ⟨i,Q,a,b,c,d,g,s,v,m,p⟩ := h x l u
  exact ⟨i,Q,a,b,c,d,g,s,v,m,p⟩

theorem allPoints (h : Host P) (n : ℕ) (l : x < power n) :
    ∃ i, rank P i = x ∧ (omega0 ≤ x → Descent.inside standard P.dom i) ∧
      ∀ o, ¬Dynamic o (15+n) P i := by
  obtain ⟨i,e⟩ := R5KIndexedHost.fullAt (((l.trans (small n)).trans range.2.2.1).trans_eq h.1.symm)
  refine ⟨i,e,fun k => ?_,fun _ => excludes (e.trans_lt l)⟩
  by_contra a
  exact (natCast_lt_omega0 i).not_ge (k.trans (e.ge.trans (R5KIndexedHost.outside (P:=P) a)))

/-- 每个正有限档含本档端点的整个程序。宿主截点再升一档。 -/
theorem finite (h : Host P) (n : ℕ) :
    ∃ i Q, Cut P Q i (power (n+1)) ∧ ∀ o : OrderD,
      (∀ j, ¬Dynamic o (15+(n+1)) Q j) ∧ graph.Script o Q ∧
      ¬Dynamic o (15+(n+2)) P i.val := by
  have low : upper ≤ power (n+1) := (lowerZeta.trans_eq first.symm).le.trans
    (increasing.monotone (Nat.succ_pos _))
  obtain ⟨i,Q,c⟩ := h.2.2.2 _ low ((small _).trans range.2.2.1)
  refine ⟨i,Q,c,fun o => ?_⟩
  have a := uniform o c.full.le
  exact ⟨a.1,a.2,excludes (c.atFull.trans_lt (increasing (Nat.lt_succ_self _)))⟩

/-- 端点采用真正的 top 票据，未赋予 top 一个有限档位。 -/
theorem ceiling (l : rank Q i < cap) : ∀ B ρ, ¬Bad B o ρ Q i [top] := by
  intro B ρ a
  have low : Earn B o ρ Q [] 0 := fun _ _ => bot_le
  exact l.not_ge (by simpa using Fixed.forceTop.add low i a)

theorem endpoint (h : Host P) :
    ∃ i Q, Cut P Q i cap ∧
      (∀ j, ∃ n, ∀ o, ¬Dynamic o (15+n) Q j) ∧
      (∀ o j B ρ, ¬Bad B o ρ Q j [top]) ∧
      ∀ x < cap, ∃ j n, rank Q j = x ∧ x < power n ∧ ∀ o, ¬Dynamic o (15+n) Q j := by
  obtain ⟨i,Q,c⟩ := h.2.2.2 _ (lowerZeta.trans zetaCap).le range.2.2.1
  letI := Q.full.wo
  have lt (j : ℕ) : rank Q j < cap := (typein_lt_type Q.full.lt j).trans_eq c.full
  refine ⟨i,Q,c,?_,fun _ j => ceiling (lt j),?_⟩
  · intro j
    obtain ⟨n,k⟩ := Fixed.cofinal (lt j)
    exact ⟨n,fun _ => excludes k⟩
  intro x l
  obtain ⟨j,e⟩ := c.points x l
  obtain ⟨n,k⟩ := Fixed.cofinal l
  exact ⟨j,n,e,k,fun _ => excludes (e.trans_lt k)⟩

/-- 即使截点很小，先对 ω+x 选价，也可同时测试截点和整段。 -/
theorem interval (p : RealSource P) (l : x < P.otp) (u : x < cap) :
    ∃ (i : Dom P) (Q : Declared.Order) (n : ℕ), @typein _ (rel P) P.wo i = x ∧
      Q.rel = P.rel ∧ Q.otp = x ∧ RealSource Q ∧ Q.full.otp < power n ∧
      ∀ o, ¬Dynamic o (15+n) P i.val ∧ (∀ j, ¬Dynamic o (15+n) Q j) ∧ graph.Script o Q := by
  obtain ⟨i,Q,r,_,b,c,e,q,_⟩ := R5KIndexedHost.sectionAt p.1 l
  have pr := isPrincipal_add_omega0_opow (zeta * omega0)
  rw [opow_mul,Fixed.fixed] at pr
  obtain ⟨n,t⟩ := Fixed.cofinal (pr (omegaZeta.trans zetaCap) u)
  have k := R5KFairLevels.padding Q
  rw [e] at k
  exact ⟨i,Q,n,r,c,e,q,k.trans_lt t,fun o => ⟨excludes (b.trans_lt t),uniform o (k.trans t.le)⟩⟩

#print axioms finite
#print axioms endpoint
#print axioms interval
end R5KFixedTests
