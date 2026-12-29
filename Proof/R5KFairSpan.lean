import R5KFairSpanCeiling
import R5KFairSpanThreshold

/-! Two sufficient tests. Full compilation takes a bound uniform in the
numbers of each input. Cofinality alone suffices for the strict comparison. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairSpan
open R5KLowerGap R5KLogic R5KWorlds R5KFairCompile R5KFairAudit Ordinal
open R5KLowerRestart.FairRun (graph order fits)
open R5KFairLevels (O)
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin R4Logic GapStudy.Separation
variable {Q P : Declared.Order} {o : OrderD} {α : O}

theorem available (o : OrderD) (l : α < omega0 ^ omega0) : ∃ n, CheckPoint o n α := by
  obtain ⟨P,e,d,m,eq,_,fin,sub,_,ht,cut,_,_⟩ := sourceInterval le_rfl higher
  letI := P.full.wo
  have lt := l.trans R5KFairLevels.higher
  obtain ⟨i,t⟩ := typein_surj P.full.lt ((lt.trans_eq eq.symm).trans_le P.bound)
  obtain ⟨a,b,r⟩ := ((isNormal_opow one_lt_omega0).lt_iff_exists_lt isSuccLimit_omega0).mp l
  obtain ⟨k,rfl⟩ := lt_omega0.mp b
  let L := width P m
  let n := max (15+k) (bank L (fuel L m))
  refine ⟨n,P,i,e,d,L,m,fin,sub,ht,cut,le_rfl,le_max_right ..,t.ge,?_⟩
  intro test
  have c := (tested d ht cut le_rfl (le_max_right _ _)).mp test
  have high := ((Gain.one o).iter one_pos k).floor (c.lower (le_max_left ..))
  rw [one_mul] at high
  exact r.not_ge (high.trans_eq t)

def Covered (o : OrderD) (Q : Declared.Order) :=
  Q.otp < bound ∨
  (∃ n α, CheckPoint o n α ∧ Q.full.otp < Order.succ α * omega0 ^ omega0) ∨
  ∃ n k : ℕ, ∀ i, ∃ α, CheckPoint o n α ∧ rank Q i < Order.succ α * omega0 ^ (k : O)

theorem Covered.script (h : Covered o Q) : graph.Script o Q := by
  rcases h with low|⟨_,_,test,l⟩|⟨_,_,test⟩
  · exact R5KFairSpan.script o low
  · exact test.amplify l
  exact uniform test

theorem compile (h : Record.FromTrees (Covered o)) : R5KUpper.Compile (graph.Script o) :=
  Record.compile fun Q F d m f s t ht cut => (h Q F d m f s t ht cut).script

theorem actual (h : ∀ Q, Bare.proves Schema.KNamed Q → Covered o Q) :
    Bare.pto Schema.KNamed ≤ Graph.pos o graph.a := by
  exact Bare.pto_le fun Q p => R5KFairLevels.read (h Q p).script

/-- The weaker cofinal test never assumes the supremum to be attained. -/
def Cofinal (o : OrderD) := ∀ γ < Bare.pto Schema.KNamed,
  ∃ n α, CheckPoint o n α ∧ γ < Order.succ α * omega0 ^ omega0

theorem coverPoint (h : Cofinal o) : Bare.pto Schema.KNamed ≤ Graph.pos o graph.a := by
  letI := o
  have inc : StrictMono (Inc o) := fun _ _ l => (typein_lt_typein _).mpr l
  by_contra! l
  obtain ⟨Q,_,hi⟩ : ∃ Q, Bare.proves Schema.KNamed Q ∧ Graph.pos o graph.a < Q.otp := by
    by_contra! no; exact l.not_ge (Bare.pto_le no)
  letI := Q.full.wo
  obtain ⟨i,eq⟩ := typein_surj Q.full.lt (hi.trans_le Q.bound)
  obtain ⟨n,α,c,g⟩ := h _ l
  have pos : 0 < Order.succ α := bot_le.trans_lt (Order.lt_succ _)
  have norm := (isNormal_mul_right pos).comp (isNormal_opow one_lt_omega0)
  obtain ⟨r,m,z⟩ := (norm.lt_iff_exists_lt isSuccLimit_omega0).mp g
  obtain ⟨k,rfl⟩ := lt_omega0.mp m
  let b := max n 15 + 2 + k
  obtain ⟨p,v,pv,va,e⟩ := graph.pair (bank 5 (b+9))
  obtain ⟨w,s⟩ := launch (Q:=Q) (i:=i) (o:=o) le_rfl pv e ((inc va).trans_eq eq.symm)
  have pay := paid s
  obtain ⟨_,_,_,_,_,_,_,t⟩ := s
  have bad : Charged o b Q i := ⟨_,_,(t emptyB).2,pay.lower (by unfold bank; omega)⟩
  exact z.not_ge (((c.gain.iter pos k).floor bad).trans_eq eq)

theorem compare (ac : Acc BTBMS.Std.lt tip) (h : Cofinal (order ac)) :
    Bare.pto Schema.KNamed < rho ac := by
  letI := order ac
  exact (coverPoint h).trans_lt ((typein_lt_type _ graph.a).trans_le (fits ac))

theorem failure (no : ¬ R5KUpper.Compile (graph.Script o)) :
    ∃ (Q : Declared.Order) (F : Set Formula) (d : Tree F false true [goal Q]) (m : ℕ),
      F.Finite ∧ F ⊆ Source.theory ∧ 2 ≤ m ∧ d.height+1 < m ∧ d.cuts < m ∧
      bound ≤ Q.otp ∧ ¬Covered o Q ∧ ¬graph.Script o Q ∧
      ∃ μ, Threshold o μ ∧ (⨆ i, μ i) ≤ Q.full.otp := by
  unfold R5KUpper.Compile at no
  push Not at no
  obtain ⟨Q,F,f,s,p,h⟩ := no
  obtain ⟨F,d,m,fin,sub,t,ht,cuts⟩ := finite_budget (R5KLogic.compile Q F f s p)
  obtain ⟨μ,u⟩ := threshold (o:=o) (Q:=Q) (charged h)
  exact ⟨Q,F,d,m,fin,sub,t,ht,cuts,not_lt.mp (fun l => h (script o l)),fun z => h z.script,
    h,μ,u,(u.persistent Q).mp (charged h)⟩

#print axioms available
#print axioms compile
#print axioms compare
#print axioms failure
end R5KFairSpan
