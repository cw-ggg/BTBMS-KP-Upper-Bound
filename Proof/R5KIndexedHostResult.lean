import R5KIndexedHostSource
set_option autoImplicit false
noncomputable section
namespace R5KIndexedHost
open Ordinal OneY.PairPTO OmegaY.PTO.Gap
open R5KFairCompile (OrderD)
open R5KWorlds (rank)
open R5KLowerGap (J)
open R5KLowerRestart.FairRun (graph)
open R5KFairCheckpoint (Charge CheckPoint Reached)
open R5KFairLevels (Force)
open R5KFairBoundary (Dom rel)
open R5KNextHead (bound E amount)

variable {x δ : O} {P : Declared.Order}

theorem endpoint (h : δ ≤ alpha) :
    ∃ P : Declared.Order, P.otp = δ ∧ RealSource P ∧
      ∀ x < δ, ∃ i, rank P i = x ∧ (omega0 ≤ x → Descent.inside
        OneY.PairPTO.ACA.standard P.dom i) := by
  obtain ⟨P,e,p⟩ := sourceOfType h
  refine ⟨P,e,p,fun x l => ?_⟩
  obtain ⟨i,r⟩ := fullAt (l.trans_eq e.symm)
  refine ⟨i,r,fun a => ?_⟩
  by_contra no
  exact (natCast_lt_omega0 i).not_ge (a.trans (r.ge.trans (outside (P:=P) no)))

/-- 任何有限档秩下界均可在同一真源上逐点检验。 -/
theorem testFamily (h : δ ≤ alpha) (pay : OrderD → ℕ → Declared.Order → ℕ → Prop)
    (price : ℕ → O) (floor : ∀ o n Q i, pay o n Q i → price n ≤ rank Q i)
    (cof : ∀ x < δ, ∃ n, x < price n) :
    ∃ P : Declared.Order, P.otp = δ ∧ RealSource P ∧
      ∀ x < δ, ∃ n i, rank P i = x ∧ ∀ o, ¬pay o n P i := by
  obtain ⟨P,e,p,a⟩ := endpoint h
  refine ⟨P,e,p,fun x l => ?_⟩
  obtain ⟨i,r,_⟩ := a x l
  obtain ⟨n,t⟩ := cof x l
  exact ⟨n,i,r,fun o c => t.not_ge ((floor o n P i c).trans_eq r)⟩

theorem tests : ∃ P : Declared.Order, P.otp = bound ∧ RealSource P ∧
    ∀ x < bound, ∃ n i, rank P i = x ∧ ∀ o, ¬Charge o (15+(n+1)) P i :=
  testFamily nextLt.le (fun o n => Charge o (15+(n+1))) amount
    (fun _ n _ _ => R5KFairCheckpoint.floor (R5KNextHead.stage n))
    (fun _ => R5KNextHead.cofinal)

theorem available (l : x < bound) : ∃ n, ∀ o : OrderD, CheckPoint o (15+(n+1)) x ∧ Reached o x := by
  obtain ⟨P,_,p,a⟩ := tests
  obtain ⟨n,i,r,b⟩ := a x l
  refine ⟨n,fun o => ⟨⟨P,i,p.1,r.ge,b o⟩,?_⟩⟩
  rw [← r]
  exact R5KFairCheckpoint.fromSource p.1 (fun t => b o (t _).1)

/-- 一次选择有限档，排除同一截段的所有补全点，也排除宿主的原域截点。 -/
theorem cutTests (p : RealSource P) (a : x < P.otp) (l : x < bound) :
    ∃ (i : Dom P) (Q : Declared.Order) (n : ℕ), @typein _ (rel P) P.wo i = x ∧
      Q.rel = P.rel ∧ Q.otp = x ∧ RealSource Q ∧ Q.full.otp < amount n ∧
      Force (J (15+(n+1))) (amount n) ∧ ∀ o : OrderD,
        ¬Charge o (15+(n+1)) P i.val ∧ (∀ j, ¬Charge o (15+(n+1)) Q j) ∧ graph.Script o Q := by
  obtain ⟨i,Q,r,_,u,c,e,q,_⟩ := sectionAt p.1 a
  have small : omega0 + x < bound := R5KNextHead.principal _ (R5KNextHead.large _) l
  obtain ⟨n,t⟩ := R5KNextHead.cofinal small
  have f := R5KNextHead.stage n
  have k := R5KFairLevels.padding Q
  rw [e] at k
  letI := Q.full.wo
  refine ⟨i,Q,n,r,c,e,q,k.trans_lt t,f,fun o => ⟨?_,?_,R5KFairLevels.scriptAt f (k.trans t.le) o⟩⟩
  · exact fun b => t.not_ge ((R5KFairCheckpoint.floor f b).trans u)
  intro j b
  exact (typein_lt_type Q.full.lt j).not_ge (k.trans (t.le.trans (R5KFairCheckpoint.floor f b)))

theorem sourceInterval (lo : R5KFairCheckpoint.upper ≤ x) (hi : x < bound) :
    ∃ (Q : Declared.Order) (n : ℕ), Q.otp = x ∧ RealSource Q ∧
      ¬R5KFairSpan.Ceiling.Covered Q ∧ ∀ o : OrderD,
        (∀ j, ¬Charge o (15+(n+1)) Q j) ∧ graph.Script o Q := by
  obtain ⟨P,e,_,p⟩ := host
  obtain ⟨_,Q,n,_,_,eq,q,_,_,b⟩ := cutTests p ((hi.trans nextLt).trans_eq e.symm) hi
  refine ⟨Q,n,eq,q,?_,fun o => (b o).2⟩
  rw [R5KFairSpan.Ceiling.coverage,eq]
  exact (R5KFairCheckpoint.larger.le.trans lo).not_gt

theorem absorb (l : R5KFairCheckpoint.upper ≤ x) : omega0 + x = x := by
  have h := R5KFairLevels.higher.trans (R5KFairSpan.higher.trans R5KFairCheckpoint.larger)
  have a : omega0 < omega0 ^ omega0 := by
    simpa only [opow_one] using (isNormal_opow one_lt_omega0).strictMono one_lt_omega0
  obtain ⟨y,rfl⟩ := exists_add_of_le (h.le.trans l)
  rw [← add_assoc,(isPrincipal_add_omega0_opow _).add_eq_right a]

/-- 从旧区间起，截点和截段均不受补全影响。选一次 P，再选任意阶段。 -/
theorem highInterval :
    ∃ P : Declared.Order, P.otp = alpha ∧ P.full.otp = alpha ∧ RealSource P ∧
      ∀ x, R5KFairCheckpoint.upper ≤ x → x < alpha →
        ∃ (i : Dom P) (Q : Declared.Order), @typein _ (rel P) P.wo i = x ∧ rank P i.val = x ∧
          Q.rel = P.rel ∧ Q.otp = x ∧ Q.full.otp = x ∧ RealSource Q ∧
          ¬R5KFairSpan.Ceiling.Covered Q ∧
          (∀ j, Descent.inside OneY.PairPTO.ACA.standard Q.dom j ↔
            Descent.inside OneY.PairPTO.ACA.standard P.dom j ∧ OneY.PairPTO.ACA.standard P.rel j i.val) ∧
          ∀ y < x, ∃ j, rank Q j = y := by
  obtain ⟨P,e,f,p⟩ := host
  refine ⟨P,e,f,p,fun x lo hi => ?_⟩
  obtain ⟨i,Q,r,a,b,c,d,q,u⟩ := sectionAt p.1 (hi.trans_eq e.symm)
  have k := R5KFairLevels.padding Q
  rw [d,absorb lo] at k
  refine ⟨i,Q,r,le_antisymm (b.trans_eq (absorb lo)) a,c,d,le_antisymm k (d.ge.trans Q.bound),
    q,?_,u,fun _ l => fullAt (l.trans_eq d.symm)⟩
  rw [R5KFairSpan.Ceiling.coverage,d]
  exact (R5KFairCheckpoint.larger.le.trans lo).not_gt

theorem lowerZeta : R5KFairCheckpoint.upper < zeta := by
  have w : omega0 < zeta := (R5KNextHead.large _).trans_eq (nfp_fp R5KNextHead.normalE 0)
  have q : R5KFairOverflow.Deep.cap < zeta := by
    rw [show R5KFairOverflow.Deep.cap = E (3 : ℕ) from (R5KNextHead.finite 3).symm]
    exact (R5KNextHead.normalE.strictMono ((natCast_lt_omega0 _).trans w)).trans_eq
      (nfp_fp R5KNextHead.normalE 0)
  exact R5KFairOverflow.larger.trans (R5KFairOverflow.Deep.epsSmall.trans q)

theorem zetaTests : ∃ P : Declared.Order, P.otp = zeta ∧ P.full.otp = zeta ∧ RealSource P ∧
    ∀ x < zeta, ∃ (n i : ℕ), rank P i = x ∧ x < E^[n+1] omega0 := by
  obtain ⟨_,_,_,_,all⟩ := highInterval
  obtain ⟨_,P,_,_,_,e,f,p,_,_,test⟩ := all _ lowerZeta.le zetaLt
  refine ⟨P,e,f,p,fun x l => ?_⟩
  obtain ⟨i,r⟩ := test x l
  obtain ⟨n,k⟩ := lt_nfp_iff.mp l
  refine ⟨n,i,r,k.trans_le ?_⟩
  rw [Function.iterate_succ_apply]
  exact R5KNextHead.normalE.strictMono.monotone.iterate n bot_le

/-- 新迭代的输入只用序数定义。给出端点宿主及每个严格较低秩的有限指数。 -/
theorem zetaPowerTests : ∃ P : Declared.Order, P.otp = zeta ^ omega0 ∧
    P.full.otp = zeta ^ omega0 ∧ RealSource P ∧
    ∀ x < zeta ^ omega0, ∃ (n i : ℕ), rank P i = x ∧ x < zeta ^ (n : O) := by
  have w : omega0 < zeta := (R5KNextHead.large _).trans_eq (nfp_fp R5KNextHead.normalE 0)
  have norm := isNormal_opow (one_lt_omega0.trans w)
  have b : zeta < zeta ^ omega0 := by simpa only [opow_one] using norm.strictMono one_lt_omega0
  obtain ⟨_,_,_,_,all⟩ := highInterval
  obtain ⟨_,P,_,_,_,e,f,p,_,_,test⟩ := all _ (lowerZeta.trans b).le (zetaPowLt omegaLt)
  refine ⟨P,e,f,p,fun x l => ?_⟩
  obtain ⟨i,r⟩ := test x l
  obtain ⟨y,k,h⟩ := (norm.lt_iff_exists_lt isSuccLimit_omega0).mp l
  obtain ⟨n,rfl⟩ := lt_omega0.mp k
  exact ⟨n,i,r,h⟩

#print axioms tests
#print axioms sourceInterval
#print axioms highInterval
#print axioms zetaPowerTests
end R5KIndexedHost
