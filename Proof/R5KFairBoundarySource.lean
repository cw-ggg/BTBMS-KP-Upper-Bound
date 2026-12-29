import R5KFairBoundaryMenu
import R5KFairBoundarySide

/-! Real K sources at the cutoff. Only one tree and two interpretations
are needed in the exclusion criterion. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairBoundary
open R5KLowerGap R5KWorlds R5KFairCompile R5KFairAudit R5KFairSelect R5KFairEscape
open R5KFairSimultaneous R5KLogic OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic
open R5KFairLevels (O)
open R5KFairCheckpoint (target Cofinal upper Both)
open R5KLowerRestart.FairRun (graph order)
open OmegaY.PTO.Gap.Thin GapStudy.Separation Ordinal
open scoped Classical
variable {F : Set Formula} {o : OrderD} {Q : Declared.Order} {μ : ℕ → O}
  {d : Tree F false true [goal Q]} {s t : Site} {D : Set ℕ} {L : ℕ → ℕ}

/-- The upper endpoint of the K spectrum is never presumed attained. -/
structure Candidate (o : OrderD) (Q : Declared.Order) : Prop where
  proof : Bare.proves Schema.KNamed Q
  proper : Q.otp < target
  high : R5KFairCheckpoint.upper ≤ Q.otp
  full : Q.full.otp = Q.otp
  shape : ∃ ξ : O, 0 < ξ ∧ Q.otp = omega0 ^ (omega0 * ξ)
  each : ∀ i, ¬Both o Q i
  side : (NewBelow o Q.otp ∧ ∃ ξ : O, 0 < ξ ∧ Q.otp = omega0 ^ (exponent * ξ)) ∨ OldBelow o Q.otp

theorem candidate (a : Boundary o μ) (p : Bare.proves Schema.KNamed Q) (e : Q.otp = peak μ) :
    Candidate o Q := by
  letI := Q.full.wo
  have u := a.toPrices.atPeak e
  refine ⟨p,e.trans_lt a.low,a.high.trans_eq e.symm,u.trans e.symm,e.symm ▸ a.toPrices.shape,?_,?_⟩
  · exact fun i b => ((typein_lt_type Q.full.lt i).trans_eq u).not_ge ((a.toPrices.both Q i).mp b)
  rw [e]
  exact (alternatives a).imp_right And.left

theorem source (p : Bare.proves Schema.KNamed Q) : ∃ F, Essential Q F := by
  obtain ⟨F,d,_,f,sub,_⟩ := finite_budget (root_of_proof Q p)
  obtain ⟨G,_,e⟩ := minimize_source f sub ⟨d⟩
  exact ⟨G,e⟩

theorem original (Q : Declared.Order) : Unbounded Q (Descent.inside OneY.PairPTO.ACA.standard Q.dom) := by
  letI := Q.wo
  letI := Q.full.wo
  intro β l
  obtain ⟨i,e⟩ := typein_surj (rel Q) l
  have le (x : Dom Q) : typein (rel Q) x ≤ rank Q x.val := by
    induction x using Q.wo.wf.induction with
    | h x ih =>
      by_contra! k
      obtain ⟨y,f⟩ := typein_surj (rel Q) (k.trans (typein_lt_type (rel Q) x))
      have lt := (typein_lt_typein (rel Q)).mp (f.trans_lt k)
      have r : Q.full.lt y.val x.val := (Declared.within y.property x.property).mpr lt
      exact ((typein_lt_typein Q.full.lt).mpr r).not_ge (f.ge.trans (ih y lt))
  exact ⟨i.val,i.property,e.ge.trans (le i)⟩

/-- Two fixed addresses. Assignments are fixed before the finite batch of
extra markers is chosen. Both histories are replayed at one old world. -/
def Repeat (o : OrderD) (d : Tree F false true [goal Q]) (D : Set ℕ) (L : ℕ → ℕ)
    (s t : Site) := ∀ M, ∃ x, Live o Q x ∧ M ≤ x.m ∧ x.i ∈ D ∧ x.L = L x.m ∧
      x.n = bank x.L (fuel x.L x.m)+1 ∧ Fits x.m (d,param) ∧
      (∃ τ, OnSite param o x.ρ Q d x.i x.L x.w s τ ∧ Shared param o x.ρ Q d x.i x.L x.w s τ) ∧
      ∃ σ, Shared reg o x.ρ Q d x.i x.L x.w t σ ∧ Regular.Outcome t.2 σ

theorem Live.paid {x : Scene} (h : Live o Q x) {n : ℕ} (l : n ≤ x.m) : PairAt o n Q x.i := by
  have p := h.price
  unfold bank fuel at p
  obtain ⟨σ,u,_,k,g⟩ := h.finiteKeys
  have c := h.common.2 emptyB
  refine ⟨⟨_,σ,_,g ∅ (by simp [Tail]) _ (Finset.mem_insert_self ..),?_⟩,
    x.ρ,x.w,⟨c.lose,le_rfl,c.num,c.bad⟩,h.pay.lower (by omega)⟩
  exact R5KFairLevels.Pay.lower k (by omega)

theorem Repeat.lasts (r : Repeat o d D L s t) : Lasts o Q := by
  intro n
  obtain ⟨x,b,g,_⟩ := r n
  exact ⟨_,b.paid g⟩

theorem escape (a : Candidate o Q) (i : ℕ) :
    ∃ M, ∀ x, Live o Q x → M ≤ x.m → rank Q i < rank Q x.i := by
  have u := a.each i
  unfold Both at u
  obtain ⟨n,k⟩ := not_forall.mp u
  exact ⟨n,fun _ b l => lt_of_not_ge fun le => k ((b.paid l).above le)⟩

theorem repeatPair (a : Prices o μ) (h : peak μ ≤ Q.otp) (d : Tree F false true [goal Q])
    (co : Unbounded Q D) (b : ∀ m, width Q m ≤ L m) :
    ∃ s ∈ sites d [], ∃ t ∈ sites d [], Repeat o d D L s t := by
  obtain ⟨addr,mem,r⟩ := menus a h F co L b
  refine ⟨_,mem (d,param),_,mem (d,reg),fun M => ?_⟩
  obtain ⟨x,k,l,⟨u,v,f⟩,g⟩ := r M {(d,param),(d,reg)}
  have z := g (d,param) (by simp)
  exact ⟨x,k,l,u,v,f,z.fit,z.guarded (paramClean d _),(g (d,reg) (by simp)).regular rfl⟩

/-- Up to a proper type it is enough to exhibit one presentation, one
minimal stock, one tree, one unbounded sample and one width schedule. -/
def Exclusion (o : OrderD) := ∀ Q, Candidate o Q →
  ∃ P : Declared.Order, Bare.proves Schema.KNamed P ∧ P.otp = Q.otp ∧
    ∃ F, Essential P F ∧ ∃ (d : Tree F false true [goal P]) (D : Set ℕ) (L : ℕ → ℕ),
      Unbounded P D ∧ (∀ m, width P m ≤ L m) ∧
      ∀ s ∈ sites d [], ∀ t ∈ sites d [], ¬Repeat o d D L s t

theorem noLasts (h : Cofinal o) (l : Q.otp < target) : ¬Lasts o Q := by
  intro k
  obtain ⟨μ,a⟩ := pricesExist k
  obtain ⟨P,i,_,e⟩ := R5KFairCheckpoint.sourceAt l
  exact R5KFairCheckpoint.excludes (h _ l) e.le
    ((a.both P i).mpr (((a.lasts Q).mp k).trans_eq e.symm))

theorem criterion : Cofinal o ↔ Exclusion o := by
  constructor
  · intro h Q a
    obtain ⟨F,z⟩ := source a.proof
    obtain ⟨d⟩ := z.proof
    exact ⟨Q,a.proof,rfl,F,z,d,_,width Q,original Q,fun _ => le_rfl,
      fun _ _ _ _ r => noLasts h a.proper r.lasts⟩
  intro h
  by_contra no
  obtain ⟨μ,a⟩ := obstruction no
  obtain ⟨Q,p,e⟩ := spectrum a.low
  obtain ⟨P,_,k,_,_,d,D,L,c,b,t⟩ := h Q (candidate a p e)
  obtain ⟨s,m,u,n,r⟩ := repeatPair a.toPrices (k.trans e).ge d c b
  exact t s m u n r

theorem strict (ac : Acc BTBMS.Std.lt tip) (h : Exclusion (order ac)) : target < rho ac :=
  R5KFairCheckpoint.compare ac (criterion.mpr h)

theorem noSelection (a : Lasts o Q) (F : Set Formula) :
    ¬Adaptive o Q F ∧ ∀ d : Tree F false true [goal Q], ¬Select o Q d := by
  have no : ¬Ceiling o Q := by
    rintro ⟨k,t⟩
    obtain ⟨i,_,ρ,w,c,p⟩ := a (bank 5 k)
    exact t ρ i w c.lose p c.num c.bad
  exact ⟨fun h => no (adaptive_bound h),fun d h => no ((select_iff d).mp h)⟩

theorem failure (h : ¬Cofinal o) : ∃ μ, Boundary o μ ∧
    (∃ Q : Declared.Order, Q.otp = peak μ ∧ Candidate o Q ∧ ∃ F, Essential Q F) ∧
    (∀ Q : Declared.Order, Q.otp < peak μ → graph.Script o Q) ∧
    ∀ Q : Declared.Order, Q.otp = peak μ →
      Q.full.otp = Q.otp ∧ (∀ i, ¬Both o Q i) ∧ Lasts o Q ∧
      ∀ F, (¬Adaptive o Q F ∧ ∀ d : Tree F false true [goal Q], ¬Select o Q d) ∧
        ∀ (d : Tree F false true [goal Q]) (D : Set ℕ) (L : ℕ → ℕ),
          Unbounded Q D → (∀ m, width Q m ≤ L m) →
          ∃ s ∈ sites d [], ∃ t ∈ sites d [], Repeat o d D L s t := by
  obtain ⟨μ,a⟩ := obstruction h
  obtain ⟨Q,p,e⟩ := spectrum a.low
  refine ⟨μ,a,⟨Q,e,candidate a p e,source p⟩,fun _ => a.toPrices.below,?_⟩
  intro P eq
  letI := P.full.wo
  have u := a.toPrices.atPeak eq
  have k := (a.toPrices.lasts P).mpr eq.ge
  exact ⟨u.trans eq.symm,fun i b => ((typein_lt_type P.full.lt i).trans_eq u).not_ge
    ((a.toPrices.both P i).mp b),k,fun F => ⟨noSelection k F,
      fun d _ _ => repeatPair a.toPrices eq.ge d⟩⟩

#print axioms criterion
#print axioms strict
#print axioms failure
end R5KFairBoundary
