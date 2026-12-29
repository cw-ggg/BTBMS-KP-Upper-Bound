import R5KFairMobileUnionGate
set_option autoImplicit false
noncomputable section
namespace R5KFairMobileUnion
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobile
open R5KLowerRestart.FairRun (X graph)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairAudit R5KFairSimultaneous R5KFairSelect
open R5KWorlds (rank)
variable {α : Type} {w v u : World} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {i L m k n q : ℕ} {f g : X → X} {x : X} {A : N α} {σ : α → U} {τ : α → Obj}
  {a c : α} {F : Set Formula} {Γ : List (N α)} {s : Site} {r : List Bool}
variable {η : ℕ → U} {d : Tree F false true [goal Q]}

structure Same (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (i L m : ℕ) (v : World) : Prop where
  common : R5KFairEscape.Common o ρ Q i m L v
  diagram : Diagram o ρ L v
  width : R5KFairCompile.width Q m ≤ L

/-- One actual endpoint, with a second body's *positive label only*. -/
structure RecordAt (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (i L : ℕ) (v : World)
    (d : Tree F false true [goal Q]) (s : Site) (η : ℕ → U) : Prop where
  actual : Actual body o ρ Q d i L v s (code η)
  failure : Failure η s.2
  extra : ∃ j ∈ (tr id true s.2).params, ¬Basic (η j)
  positive : Yes R5KFairEnlarge.B o ρ v (tr (code η) true s.2)
  different : ¬Actual R5KFairEnlarge.B o ρ Q d i L v s (code η)
  gate : Chosen s η d [] init → Gate o ρ Q i L v s η d [] init

theorem Same.run (j : Same o ρ Q i L m v) (ht : d.height+1 < m) (cut : d.cuts < m)
    (p : Path s η d [] init) : RecordAt o ρ Q i L v d s η := by
  have wd := j.width
  unfold R5KFairCompile.width at wd
  have fee : Pay v (bank L (L+1+d.height+1)) := j.common.1.lower (by unfold bank fuel; omega)
  have a := replay j.diagram (j.common.2 body) p (by omega) (by omega) fee
  have bad := failure o a.data.base p.data.2.2.2
  have pos := enlarge bad j.diagram a.data.cap
  refine ⟨a,bad,used_extra o a.data.base p.data.2.2.2,pos,
    fun t => conflict a.obs.1.lose pos t.obs.2.2.2.1,fun t => ?_⟩
  apply crossing j.diagram (j.common.2 body) d t rfl rfl _ _ (by omega) fee
  · intro y; exact ⟨if y then 1 else 0,by cases y <;> rfl⟩
  intro D r; obtain rfl := List.mem_singleton.mp r; omega

theorem Same.move (j : Same o ρ Q i L m v) (a : Pass o ρ v u q f) (b : bank L (fuel L m) ≤ q) :
    Same o ρ Q i L m u :=
  ⟨⟨a.paid.lower b,fun C => (j.common.2 C).move (asStep a (k := 0) (by unfold bank fuel at *; omega))⟩,
    j.diagram.move a.toKeep (by unfold bank fuel at *; omega),j.width⟩

/-- The input history can have any endpoint, support, price, order proof or
valuation. Only its original tree and source address are kept fixed. -/
theorem Same.recycle (j : Same o ρ Q i L m v) (ht : d.height+1 < m) (cut : d.cuts < m)
    {o' : OrderD} {ρ' : Valuation} {i' L' : ℕ} {δ : ℕ → Obj}
    (z : Visit body o' ρ' Q i' L' d initial w) (h : History body o' ρ' Q i' L' u s δ d [] initial w)
    (large : L'+1 ≤ n) : ∃ η, AllLink n u η δ ∧ RecordAt o ρ Q i L v d s η := by
  obtain ⟨η,p,a⟩ := recover_root z h large
  exact ⟨η,a,j.run ht cut p⟩

theorem same_edge (bud : R5KFairCompile.width Q m ≤ L) {p t : D} (l : p < t)
    (e : Edge (bank L (fuel L m + 9)) p.val t.val) :
    Inc o t < rank Q i ↔ ∃ v, Started o Q i L (fuel L m) (single i p t l) v ∧
      Same o (rank Q) Q i L m v := by
  constructor
  · intro h
    obtain ⟨w,⟨loss,fee,a,f,g,t₁,t₂,z⟩,cash⟩ := funded 0 (by unfold R5KFairCompile.width at bud; omega) l e h
    obtain ⟨v,k,x,r⟩ := fresh cash.pay (show bank L (fuel L m+7) < bank L (fuel L m+8) by unfold bank; omega)
    have step : Step o (rank Q) w v L (fuel L m+7) k :=
      ⟨r.toKeep,t₂.lose.down r.lt.le r.same,r.paid⟩
    have core (C : Body) := (z C).2.move step
    exact ⟨v,⟨loss,fee,a,f,k ∘ g,t₁,⟨chain t₂.toKeep step.toKeep le_rfl,step.lose,r.paid⟩,
      fun C => ⟨(z C).1,core C⟩⟩,⟨r.paid.lower (by unfold bank; omega),core⟩,
      install r (by unfold bank fuel; omega),bud⟩
  rintro ⟨v,a,_⟩; exact a.1 i (Finset.mem_singleton_self _)

theorem saturate (bud : R5KFairCompile.width Q m ≤ L) (z : Core emptyB o ρ Q i L w)
    (pay : Pay w (bank L (fuel L m)+1)) :
    ∃ v f, Pass o ρ w v (bank L (fuel L m)) f ∧ v.d < w.d ∧ v.A = w.A ∧ Same o ρ Q i L m v := by
  obtain ⟨v,f,x,r⟩ := fresh pay (Nat.lt_succ_self _)
  have step : Step o ρ w v L (fuel L m) f := ⟨r.toKeep,z.lose.down r.lt.le r.same,r.paid⟩
  exact ⟨v,f,⟨reduceKeep r.toKeep (Nat.le_succ _),step.lose,r.paid⟩,r.lt,r.same,
    ⟨r.paid,fun C => switch C (z.move step)⟩,install r (by unfold bank fuel; omega),bud⟩
end R5KFairMobileUnion
