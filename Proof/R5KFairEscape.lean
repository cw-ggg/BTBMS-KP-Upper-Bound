import R5KFairEscapeCopy

/-! Actual recurring sites in a minimal finite source. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairEscape
open R5KFairSimultaneous R5KFairAudit R5KFairAxioms R5KFairCompile R5KLogic R5KLowerGap
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic Function R5KWorlds
open OmegaY.PTO.Gap.Thin GapStudy.Separation
open R5KLowerRestart.FairRun (graph order)
open scoped Classical
variable {F : Set Formula} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {w u : World} {i L m : ℕ} {s t : Site} {d : Tree F false true [goal Q]}
  {D₀ : Finset Body} {T : Finset Formula} {p : Formula} {τ : ℕ → Obj}

def Repeats (o : OrderD) (Q : Declared.Order) (d : Tree F false true [goal Q])
    (i m : ℕ) (D₀ : Finset Body) (T : Finset Formula) (s t : Site) :=
  ∀ M, ∃ L ≥ M, PairReturn o Q d i m L D₀ T s t

theorem persistent (h : Repeats o Q d i m D₀ T s t) : R5KFairInduction.Persistent o Q s.2 := by
  intro L len _ k
  obtain ⟨U,b,g⟩ := h (max L k)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,j,_⟩ := g
  obtain ⟨z,pay,_,n,_⟩ := j.obs
  exact ⟨rank Q,i,_,_,⟨z.lose,len,z.num,z.bad⟩,pay.lower (by unfold bank; omega),j.data.ready,n⟩

def Indispensable (Q : Declared.Order) (F : Set Formula) (p : Formula) :=
  p ∈ F ∧ Source.Base p ∧ Residual p ∧ ¬Prov (F \ {p}) false true [goal Q] ∧
    ∀ e : Tree F false true [goal Q], ∃ r, (r,p) ∈ sites e []

structure Needed (o : OrderD) (Q : Declared.Order) (d : Tree F false true [goal Q])
    (i m : ℕ) (D₀ : Finset Body) (T : Finset Formula) (s t : Site) : Prop where
  old : s ∈ sites d [] ∧ s.2 ∈ T
  new : t ∈ sites d [] ∧ t.2 ∈ T
  laws : ∀ p ∈ T, Indispensable Q F p
  escapes : ¬R5KFairInduction.Covered s.2 ∧ R5KFairInduction.Remaining o Q s.2
  beyond : R5KFairFamilies.Residual t.2 ∧ ¬R5KFairFamilies.Supported t.2 ∧ t.2 ≠ oneReq
  repeats : Repeats o Q d i m D₀ T s t

theorem necessary (runs : Runs o Q i) (ess : Essential Q F) (d : Tree F false true [goal Q])
    (ht : d.height+1 < m) (cuts : d.cuts < m) (D₀ : Finset Body) (old : body ∈ D₀) (new : family ∈ D₀) :
    ∃ T s t, Needed o Q d i m D₀ T s t := by
  obtain ⟨T,s,t,r⟩ := recurrent_pair runs ht cuts D₀ old new
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,bar,sm,tm,_,_,x,y⟩ := r 0
  have b := persistent (show Repeats o Q d i m D₀ T s t from r)
  refine ⟨T,s,t,⟨x.mem,sm⟩,⟨y.mem,tm⟩,?_,
    ⟨fun c => c.excludes b,R5KFairInduction.sharpen x.data.residual b⟩,y.familyResidual,r⟩
  intro p e
  obtain ⟨j,k,z,_⟩ := bar.formulas p e
  exact ⟨j,k,z,ess.indispensable j,fun e => ess.occurs e j⟩

/-- At a common endpoint the unused tree reserve and the seven starting
steps are still available for the missing-input argument. -/
theorem surplus (h : OnSite body o (rank Q) Q d i L w s τ)
    (start : Started o Q i L (fuel L m) u w) (eq : s.2 = Schema.collect p)
    (mat : Matrix true p) (fresh : ¬p.free false 3) (z : Obj) (a : Avail w z)
    (S : Finset Obj) (b : 3*size (Schema.collect p) + 4*S.card ≤ 3*L + m + 8) :
    ∃ x, R5KFairAxioms.member x (τ 2) ∧ x ∉ S ∧
      ∀ y, R5KFairAxioms.member y z → ¬Solved τ p x y := by
  obtain ⟨_,_,_,_,_,_,step,_⟩ := start
  let D := size (Schema.collect p)
  have pay : Pay w (bank D (D+4*S.card+1)) := step.paid.lower (by unfold bank fuel D; omega)
  have neg := h.obs.2.2.2.1
  rw [eq] at neg
  have t := misses S.card mat fresh h.data.ready a step.lose pay le_rfl (Nat.lt_succ_self _)
    neg (S := S) le_rfl
  unfold R5KFairSimultaneous.Except at t; push Not at t; exact t

theorem spectrum (ac : Acc BTBMS.Std.lt tip) : Bare.pto Schema.KNamed < rho ac ∨
    ∃ (Q : Declared.Order) (i : ℕ) (F : Set Formula), Bare.proves Schema.KNamed Q ∧
      Inc (order ac) graph.a < Q.otp ∧ Inc (order ac) graph.a = rank Q i ∧
      ¬graph.Script (order ac) Q ∧ Essential Q F ∧ Runs (order ac) Q i ∧
      ∀ (d : Tree F false true [goal Q]) (m : ℕ), d.height+1 < m → d.cuts < m →
        ∀ D₀ : Finset Body, body ∈ D₀ → family ∈ D₀ →
          ∃ T s t, Needed (order ac) Q d i m D₀ T s t := by
  rcases R5KFairSimultaneous.spectrum ac with h|⟨Q,i,p,l,e,no,⟨F,ess⟩,r⟩
  · exact .inl h
  exact .inr ⟨Q,i,F,p,l,e,no,ess,r,fun d _ => necessary r ess d⟩
end R5KFairEscape
