import R5KFairEscapeScript
import R5KFairFamilies
import R5KFairInduction

/-! Paid examples can coexist, independently of source membership or actual visits. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairEscape
open R5KFairSimultaneous R5KFairAudit R5KFairAxioms R5KFairCompile R5KLogic R5KLowerGap
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic Function R5KWorlds
open OmegaY.PTO.Gap.Thin GapStudy.Separation
open R5KLowerRestart.FairRun (X graph)
open scoped Classical
variable {F : Set Formula} {B : Body} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {w u v x : World} {i L U m n q : ℕ} {s : Site} {d : Tree F false true [goal Q]}
  {g : X → X} {p : Formula} {τ : ℕ → Obj}

abbrev family := R5KFairFamilies.body
abbrev oneReq := Schema.collect R5KFairFamilies.single
abbrev twoReq := Schema.collect R5KFairFamilies.withOmega
abbrev loopReq := R5KFairInduction.source

theorem inclusion (h : Supported p) : R5KFairFamilies.Supported p := by
  cases h with
  | ext => exact .ext
  | pair => exact .pair
  | union => exact .union
  | separate m r => exact .separate m r
  | constant a b c => exact .constant a b c
  | copy => exact .copy
  | gather => exact .gather

theorem familyClean (d : Tree F false true [goal Q]) : Clean family o ρ Q d i L m w := by
  rintro u A ⟨_,_,_,_,t⟩ _
  constructor
  · rintro rfl; exact R5KFairFamilies.trace_good t
  · rintro y a rfl; exact R5KFairFamilies.trace_test a t
  · rintro P y e l a rfl; exact R5KFairFamilies.trace_root e l a t
  rintro p _ b τ a rfl
  have ng : ¬Supported p := fun h => (inclusion h).excluded a t
  cases R5KFairFamilies.classify b a t with
  | collect g j _ => exact .collect g j ng
  | induction g j _ => exact .induction g j ng

theorem OnSite.familyResidual (h : OnSite family o ρ Q d i L w s τ) :
    R5KFairFamilies.Residual s.2 ∧ ¬R5KFairFamilies.Supported s.2 ∧ s.2 ≠ oneReq := by
  have t := h.obs.2.2.2.2
  have no : ¬R5KFairFamilies.Supported s.2 := fun j => j.excluded h.data.ready t
  exact ⟨R5KFairFamilies.classify h.data.base h.data.ready t,no,fun e => no (e ▸ .singletons)⟩

abbrev Negative (B : Body) (o : OrderD) (ρ : Valuation) (w : World) (p : Formula) :=
  No B o ρ w (tr allZero true p)

theorem persist (a : Keep w v q g) (high : bank 10 1 ≤ q) (b : size p ≤ 10)
    (t : Negative B o ρ w p) : Negative B o ρ v p := by
  have j := H.carry t a (lt_of_lt_of_le (b := bank 10 1) (cheap (by
    rw [depth,N.depth_dual,R5KFairInduction.depth_eq]; exact b) 1) high)
  rw [R5KFairCompile.move,N.map_dual,tr_map,show shift g ∘ allZero = allZero from rfl] at j
  exact j

structure Examples (o : OrderD) (ρ : Valuation) (w : World) : Prop where
  single : Negative body o ρ w oneReq
  loop : Negative body o ρ w loopReq
  double : Negative family o ρ w twoReq

theorem Examples.move (a : Examples o ρ w) (k : Keep w v q g) (high : bank 10 1 ≤ q) :
    Examples o ρ v :=
  ⟨persist k high (by exact Nat.le_succ 9) a.single,
    persist k high (by rw [loopReq,R5KFairInduction.depth]; decide) a.loop,
    persist k high le_rfl a.double⟩

theorem together (a : Started o Q i U (fuel U m) x w) (big : 10 ≤ L) (minm : 2 ≤ m)
    (spare : L + charge m ≤ U) :
    ∃ v, Started o Q i L (fuel L m) x v ∧ Examples o (rank Q) v := by
  have r := charge_ok spare
  have len : 10 ≤ U := by omega
  have t := paid a
  have loss : Lose o (rank Q) w := by
    obtain ⟨_,_,_,_,_,_,_,z⟩ := a; exact (z body).2.lose
  have paid' : Pay w (bank U (U+1+3)) := t.lower (by unfold bank fuel; omega)
  obtain ⟨_,_,s₁,k₁⟩ := single_negative loss (by omega) (by omega) paid'
  obtain ⟨_,_,s₂,k₂⟩ := R5KFairInduction.negative s₁.lose (by omega) (by omega) s₁.paid
  obtain ⟨v,_,s₃,k₃⟩ := R5KFairFamilies.double_negative s₂.lose len (by omega) s₂.paid
  have e₁ := reduceKeep s₁.toKeep (r.trans (by unfold bank; omega))
  have e₂ := reduceKeep s₂.toKeep (r.trans (by unfold bank; omega))
  have e₃ := reduceKeep s₃.toKeep (r.trans (by unfold bank; omega))
  have h := chain e₂ e₃ le_rfl
  have all := chain e₁ h le_rfl
  have high : bank 10 1 ≤ reserve L m := by unfold reserve bank fuel; omega
  exact ⟨v,reset a r (by omega) s₃.lose s₃.paid all,
    persist h high (Nat.le_succ 9) k₁,persist e₃ high (by exact Nat.le.intro (rfl : 5+5=10)) k₂,k₃⟩

theorem separated (a : Examples o ρ w) (l : Lose o ρ w) (p : Pay w (bank L (L+1)))
    (big : 10 ≤ L) :
    Trace body o ρ L (L+1) w (tr allZero true oneReq) ∧
    Trace body o ρ L (L+1) w (tr allZero true loopReq) ∧
    Trace family o ρ L (L+1) w (tr allZero true twoReq) ∧
    ∀ σ, Ready w σ → ¬No family o ρ w (tr σ true oneReq) := by
  refine ⟨track_source' (zero_ready w) l p (by rw [oneReq,R5KFairFamilies.single_size]; omega)
    (by rw [oneReq,R5KFairFamilies.single_size]; omega) a.single,
    track_source' (zero_ready w) l p (by rw [loopReq,R5KFairInduction.depth]; omega)
      (by rw [loopReq,R5KFairInduction.depth]; omega) a.loop,?_,
    fun _ => R5KFairFamilies.single_closed l p (by omega) (by omega)⟩
  have e : (tr id true twoReq).map allZero = tr allZero true twoReq := by rw [tr_map,comp_id]
  rw [← e]
  exact track _ l p big (by change 10 < L+1; omega) (zero_ready _) (by rw [e]; exact a.double)
end R5KFairEscape
