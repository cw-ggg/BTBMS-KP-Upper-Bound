import R5KFairBoundarySource

/-! A single budget and width per tested type. The challenged finite set
of extra numbers may depend on the proposed pair of leaf assignments. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairBoundary
open R5KLowerGap R5KWorlds R5KFairCompile R5KFairAudit R5KFairSelect R5KFairEscape
open R5KFairSimultaneous R5KLogic OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic
open R5KFairLevels (O)
open R5KFairCheckpoint (Cofinal)
open OmegaY.PTO.Gap.Thin GapStudy.Separation
open scoped Classical
variable {F : Set Formula} {o : OrderD} {Q : Declared.Order} {i m L : ℕ} {μ : ℕ → O}
  {d : Tree F false true [goal Q]}

def Rebut (o : OrderD) (d : Tree F false true [goal Q]) (i m L : ℕ) :=
  ∀ x, Live o Q x → x.i = i → x.m = m → x.L = L → x.n = bank L (fuel L m)+1 →
    ∀ s ∈ sites d [], ∀ t ∈ sites d [], ∀ τ σ,
      OnSite param o x.ρ Q d i L x.w s τ → Actual reg o x.ρ Q d i L x.w t σ →
      Regular.Outcome t.2 σ →
      ∃ S : Finset ℕ, Tail Q i S ∧ ∃ j ∈ S,
        ¬(Actual param o x.ρ Q d j L (Fold.extend x.w S) s τ ∧
          Actual reg o x.ρ Q d j L (Fold.extend x.w S) t σ)

theorem rebut (h : Rebut o d i m L) (fit : d.height+1 < m ∧ d.cuts < m)
    (b : width Q m ≤ L) : ¬PairAt o (bank L (fuel L m)+1) Q i := by
  intro a
  have f : ∀ t ∈ ({(d,param),(d,reg)} : Finset (Task F Q)), Fits m t := by
    intro t j
    rcases Finset.mem_insert.mp j with rfl|k
    · exact fit
    obtain rfl := Finset.mem_singleton.mp k
    exact fit
  obtain ⟨x,k,rfl,rfl,rfl,v,_,g⟩ := menu a f b (Nat.lt_succ_self _)
  obtain ⟨s,c,p⟩ := g (d,param) (by simp)
  obtain ⟨t,l,r⟩ := g (d,reg) (by simp)
  obtain ⟨τ,site,y⟩ := p.guarded (paramClean d _)
  obtain ⟨σ,z,out⟩ := r.regular rfl
  obtain ⟨S,sub,j,mem,no⟩ := h x k rfl rfl rfl v s c t l τ σ site z.1 out
  exact no ⟨y.2 S sub j mem,z.2 S sub j mem⟩

def OneTest (o : OrderD) := ∀ Q, Candidate o Q →
  ∃ P : Declared.Order, Bare.proves Schema.KNamed P ∧ P.otp = Q.otp ∧
    ∃ F, Essential P F ∧ ∃ (d : Tree F false true [goal P]) (m L : ℕ),
      (d.height+1 < m ∧ d.cuts < m) ∧ width P m ≤ L ∧ Unbounded P {i | Rebut o d i m L}

theorem oneTest_iff : Cofinal o ↔ OneTest o := by
  constructor
  · intro h Q a
    obtain ⟨F,z⟩ := source a.proof
    obtain ⟨d⟩ := z.proof
    have u := noLasts h a.proper
    unfold Lasts at u
    push Not at u
    obtain ⟨n,k⟩ := u
    let m := max n d.budget
    refine ⟨Q,a.proof,rfl,F,z,d,m,width Q m,⟨d.bounds.2.1.trans_le (le_max_right ..),
      d.bounds.2.2.trans_le (le_max_right ..)⟩,le_rfl,fun β l => ?_⟩
    obtain ⟨i,_,r⟩ := original Q β l
    refine ⟨i,?_,r⟩
    intro x b e g
    exact (k i (e ▸ b.paid (g.symm ▸ (le_max_left n d.budget)))).elim
  intro h
  by_contra no
  obtain ⟨μ,a⟩ := obstruction no
  obtain ⟨Q,p,e⟩ := spectrum a.low
  obtain ⟨P,_,eq,_,_,d,m,L,fit,b,co⟩ := h Q (candidate a p e)
  let n := bank L (fuel L m)+1
  obtain ⟨i,k,l⟩ := co _ ((a.toPrices.strict n).trans_eq (eq.trans e).symm)
  exact rebut k fit b (((a.toPrices.law n P i).mpr l).lower (show n ≤ 15+n by omega))

#print axioms oneTest_iff
end R5KFairBoundary
