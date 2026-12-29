import R5KFairCutTraceRecord
set_option autoImplicit false
noncomputable section
namespace R5KFairCutTrace
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobilePairs
open R5KFairMobile (Point Pairs Board startBoard om)
open R5KLowerRestart.FairRun (X graph)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairAudit R5KFairSimultaneous R5KFairSelect
open R5KWorlds (rank)
variable {α : Type} {w v u : World} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {i L m k n q : ℕ} {f g : X → X} {x : X} {A : N α} {σ : α → U} {τ : α → Obj}
  {a c : α} {F : Set Formula} {Γ : List (N α)} {s : Site} {r : List Bool}
open R5KFairMobileUnion (Same Floor minimize_pass Best Trim)
variable {η : ℕ → U} {d : Tree F false true [goal Q]}
local notation "price" => R5KFairEscape.reserve

structure Scene (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (i L m : ℕ) (v : World) : Prop where
  same : Same o ρ Q i L m v
  floor : Floor o ρ (price L m) v
  diagram : Diagram o ρ L v

theorem Joint.scene (j : Joint o Q i L m w v) : Scene o (rank Q) Q i L m v :=
  ⟨j.critical.same,j.critical.floor,j.diagram⟩

theorem scene_of_no_script (h : ¬graph.Script o Q) (bud : R5KFairCompile.width Q m ≤ L) :
    ∃ ρ i v, Scene o ρ Q i L m v := by
  have len : 5 ≤ L := by unfold R5KFairCompile.width at bud; omega
  obtain ⟨ρ,i,w,z,p⟩ := R5KFairRegular.core_of_no_script o h len (fuel L m+9)
  obtain ⟨u,k,_,r⟩ := fresh p (show price L m < bank L (fuel L m+9) by unfold R5KFairEscape.reserve bank; omega)
  obtain ⟨v,b,s,low⟩ := minimize_pass (z.lose.down r.lt.le r.same) r.paid
  have st : Step o ρ w v L (fuel L m+7) (b ∘ k) :=
    ⟨chain (reduceKeep r.toKeep (by unfold bank; omega)) s.toKeep le_rfl,s.lose,
      s.paid.lower (by unfold R5KFairEscape.reserve bank; omega)⟩
  have fee : bank L (L+1) ≤ price L m := by unfold R5KFairEscape.reserve bank fuel; omega
  have room : bank L 0 ≤ price L m := by unfold R5KFairEscape.reserve bank; omega
  exact ⟨ρ,i,v,⟨⟨s.paid.lower (by unfold R5KFairEscape.reserve bank; omega),fun C => switch C (z.move st)⟩,
    (R5KFairMobileUnion.install r fee).move s.toKeep room,bud⟩,low,(install r fee).move s.toKeep room⟩

structure Selected (d : Tree F false true [goal Q]) (s : Site) (η : ℕ → U) : Prop where
  path : Chosen s η d [] init
  tiny : ∀ i, Tiny d.cuts (η i)
  bound : ∀ i, ∀ p ∈ (η i).val.pts, p.val < om ^ (d.cuts : Ordinal)
  rigid : ∀ u δ, AllLink d.cuts u η δ → δ = out η
  run : ∀ {o : OrderD} {ρ : Valuation} {i L m : ℕ} {v : World}, Scene o ρ Q i L m v →
    d.height+1 < m → d.cuts < m → Actual body o ρ Q d i L v s (out η) ∧ Obstruction s η ∧
      ∃ j ∈ (tr id true s.2).params, (η j).val.pts ≠ []

theorem selected (d : Tree F false true [goal Q]) : ∃ s η, Selected d s η := by
  obtain ⟨s,η,p,t⟩ := select d
  refine ⟨s,η,p,t,fun i _ r => (t i).ordinal r,fun _ _ h => rigid_out h t,?_⟩
  intro o ρ i L m v j ht cut
  have wd := j.same.width
  unfold R5KFairCompile.width at wd
  have fee : Pay v (bank L (L+1+d.height+1)) := j.same.common.1.lower (by unfold bank fuel; omega)
  exact ⟨replay j.diagram (j.same.common.2 body) p.path (by omega) (by omega) fee,
    p.path.obstruction o,p.path.used o⟩

/-- The two readings use the very same pruned proof. Addresses may differ. -/
theorem trimmed (d : Tree F false true [goal Q]) : ∃ e : Tree F false true [goal Q],
    e.height ≤ d.height ∧ e.cuts ≤ d.cuts ∧ R5KFairMobileUnion.nodes e ≤ R5KFairMobileUnion.nodes d ∧
    Best e ∧ Trim e ∧ (∃ t ξ, R5KFairMobileUnion.Fixed e t ξ) ∧ ∃ s η, Selected e s η := by
  obtain ⟨e,a,b,c,k,t,u⟩ := R5KFairMobileUnion.trimmed d
  exact ⟨e,a,b,c,k,t,u,selected e⟩

def Encounter (o : OrderD) (d : Tree F false true [goal Q]) (m L : ℕ) :=
  ∃ ρ i v s η, Scene o ρ Q i L m v ∧ Selected d s η ∧ Actual body o ρ Q d i L v s (out η) ∧
    Obstruction s η ∧ ∃ j ∈ (tr id true s.2).params, (η j).val.pts ≠ []

theorem encounter (h : ¬graph.Script o Q) (ht : d.height+1 < m) (cut : d.cuts < m)
    (bud : R5KFairCompile.width Q m ≤ L) : Encounter o d m L := by
  obtain ⟨ρ,i,v,j⟩ := scene_of_no_script h bud
  obtain ⟨s,η,y⟩ := selected d
  exact ⟨ρ,i,v,s,η,j,y,y.run j ht cut⟩

theorem compile (h : ∀ (Q : Declared.Order) (F : Set Formula), Essential Q F →
    ∃ (d : Tree F false true [goal Q]) (m L : ℕ), Best d ∧ Trim d ∧ d.height+1 < m ∧ d.cuts < m ∧
      R5KFairCompile.width Q m ≤ L ∧ ¬Encounter o d m L) : R5KUpper.Compile (graph.Script o) := by
  apply Record.compile
  intro Q F d m fin sub _ _ _
  obtain ⟨G,_,ess⟩ := minimize_source fin sub (show Prov F false true [goal Q] from ⟨d⟩)
  obtain ⟨_,_,_,_,_,ht,cut,bud,no⟩ := h Q G ess
  exact Classical.byContradiction fun bad => no (encounter bad ht cut bud)

/-- Two tests on the actual selected separation, with the tree chosen
only after the common minimal endpoint. -/
def Repair (o : OrderD) (Q : Declared.Order) (F : Set Formula) :=
  ∃ m L, R5KFairCompile.width Q m ≤ L ∧ ∀ ρ i v, Scene o ρ Q i L m v →
    ∃ d : Tree F false true [goal Q], d.height+1 < m ∧ d.cuts < m ∧
      ∀ s η p, Chosen s η d [] init → (∀ j, Tiny d.cuts (η j)) →
        Actual body o ρ Q d i L v s (out η) → s.2 = sep p → Matrix true p → ¬p.free false 2 →
        ((∃ j, base j ∉ picked η p) → ∃ k, ∀ j, Mem R5KFairOrdinal.V j k ↔ base j ∈ picked η p) ∧
        ∀ q y, (η 1).val.head = .inr q → y.val.prior q → ¬Real (update η 0 y) p →
          (Tail (picked η p) y).Finite

theorem repair_compile (h : ∀ Q F, Essential Q F → Repair o Q F) : R5KUpper.Compile (graph.Script o) := by
  apply Record.compile
  intro Q F d m fin sub _ _ _
  obtain ⟨G,_,ess⟩ := minimize_source fin sub (show Prov F false true [goal Q] from ⟨d⟩)
  obtain ⟨k,L,c,r⟩ := h Q G ess
  by_contra bad
  obtain ⟨ρ,i,v,j⟩ := scene_of_no_script bad c
  obtain ⟨e,ht,cut,a⟩ := r ρ i v j
  obtain ⟨s,η,z⟩ := selected e
  obtain ⟨actual,⟨p,t,g,f,_,b⟩,_⟩ := z.run j ht cut
  obtain ⟨old,small⟩ := a s η p z.path z.tiny actual t g f
  rcases precise.mp (missing_iff.mpr b) with ⟨m,l⟩|⟨q,y,x,i,u,n⟩
  · exact l (old m)
  exact n (small q y x i u)
end R5KFairCutTrace
