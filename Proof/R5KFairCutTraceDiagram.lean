import R5KFairMobileUnion
import R5KFairMobilePairs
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
open R5KFairMobileUnion (Same Critical Floor minimize_pass)

theorem mobile_duty (l : Lose o ρ u) (p : Pay u (bank L (L+1))) (d : A.depth ≤ L)
    (h : N.Holds V σ A) : duty body u (H body o ρ u) (.src (A.map (out σ))) := by
  have neg := closed (ready u σ) (link_out u σ A.params (L+1)) h l p d (Nat.lt_succ_of_le d)
  cases A with
  | atom b e a c =>
    cases b
    · exact neg
    obtain ⟨_,board,al⟩ := link_out u σ [a,c] 0
    have eq := atomic board (al a List.mem_cons_self) (al c (List.mem_cons_of_mem _ List.mem_cons_self))
    cases e
    · exact eq.2.mp h
    exact eq.1.mp h
  | bin b P T =>
    cases b
    · exact neg
    rw [N.depth] at d
    exact ⟨closed (ready u σ) (link_out ..) h.1 l p (by omega) (by omega),
      closed (ready u σ) (link_out ..) h.2 l p (by omega) (by omega)⟩
  | quant b P =>
    cases b
    · rw [N.depth] at d
      change ∀ z, Avail u z → ¬No body o ρ u ((P.map (Option.map (out σ))).inst z)
      intro z az
      obtain ⟨_,b,e⟩ := link_out u σ (N.quant false P).params (L+2)
      obtain ⟨y,t,sub,b',hy⟩ := back b az
      have j : Link (L+1) u P.params (R5KLogic.extend σ y) (R5KLogic.extend (out σ) z) := by
        refine ⟨t,b',?_⟩
        rintro (_|a) mem
        · exact hy
        exact (e a ((N.mem_quant ..).mpr mem)).sub sub
      rw [← extend_inst]
      apply closed _ j (h y) l p (by omega) (by omega)
      rintro (_|a); exact az; exact ready u σ a
    exact neg

structure Diagram (o : OrderD) (ρ : Valuation) (L : ℕ) (v : World) : Prop where
  mobile : ∀ {β : Type} (D : N β) (η : β → U), D.depth ≤ L → N.Holds V η D →
    Yes body o ρ v (D.map (out η))

theorem install (a : Fresh w v q k f x) (r : bank L (L+1) ≤ k) : Diagram o ρ L v := by
  constructor
  · intro β D η d h
    have small := (cheap (t := .src (D.map (out η))) (by rw [depth,N.depth_map]; exact d) _).le.trans r
    refine holds.mpr ⟨x,a.memx,small.trans a.registered,lower a.edge small,?_⟩
    intro u g t l
    rw [R5KFairCompile.move,N.map_map,show shift g ∘ out η = out η from rfl]
    exact mobile_duty l ((a.follow t).2.lower r) d h
theorem Diagram.move (j : Diagram o ρ L v) (t : Keep v u q g) (r : bank L 0 ≤ q) : Diagram o ρ L u := by
  constructor
  · intro β D η d h
    have a := H.carry (j.mobile D η d h) t ((cheap (by rw [depth,N.depth_map]; exact d) _).trans_le r)
    rw [R5KFairCompile.move,N.map_map] at a; exact a
theorem Diagram.negative (j : Diagram o ρ L v) (d : A.depth ≤ L) (h : ¬N.Holds V σ A) :
    No body o ρ v (A.map (out σ)) := by
  have z := j.mobile A.dual σ (by simpa using d) ((N.holds_dual ..).mpr h)
  rwa [N.map_dual] at z

structure Joint (o : OrderD) (Q : Declared.Order) (i L m : ℕ) (w v : World) : Prop where
  critical : Critical o Q i L m w v
  diagram : Diagram o (rank Q) L v

local notation "price" => R5KFairEscape.reserve
/-- A redundant stack entry is kept during the installation. This permits
absorption of the minimizing pass into the original second step. -/
theorem joint_edge (bud : R5KFairCompile.width Q m ≤ L) {p t : D} (l : p < t)
    (e : Edge (bank L (fuel L m + 9)) p.val t.val) :
    Inc o t < rank Q i ↔ ∃ v, Joint o Q i L m (single i p t l) v := by
  constructor
  · intro hi
    obtain ⟨w,⟨loss,fee,a,f,g,t₁,t₂,z⟩,cash⟩ := funded 1 (by unfold R5KFairCompile.width at bud; omega) l e hi
    rw [Funds,List.replicate_succ] at cash
    obtain ⟨x,j,_,ed,tail⟩ := cash
    obtain ⟨u,k,_,r,h,_⟩ := freshAt j.1 ed (show bank L (fuel L m+7) < price L m by unfold R5KFairEscape.reserve bank; omega)
    have left : Funds u (price L m) 0 := Stack.future tail h
    obtain ⟨v,b,s,low⟩ := minimize_pass (t₂.lose.down r.lt.le r.same) left.pay
    have step : Step o (rank Q) w v L (fuel L m+7) (b ∘ k) :=
      ⟨chain r.toKeep s.toKeep le_rfl,s.lose,s.paid.lower (by unfold R5KFairEscape.reserve bank; omega)⟩
    have core (C : Body) := (z C).2.move step
    have diag : Diagram o (rank Q) L u := install r (by unfold bank fuel; omega)
    have width : bank L 0 ≤ price L m := by unfold R5KFairEscape.reserve bank; omega
    have old := R5KFairMobileUnion.install (o := o) (ρ := rank Q) r (show bank L (L+1) ≤ bank L (fuel L m+7) by unfold bank fuel; omega)
    have united : Same o (rank Q) Q i L m v :=
      ⟨⟨s.paid.lower (by unfold R5KFairEscape.reserve bank; omega),core⟩,old.move s.toKeep width,bud⟩
    refine ⟨v,⟨⟨loss,fee,a,f,(b ∘ k) ∘ g,t₁,⟨chain t₂.toKeep step.toKeep le_rfl,s.lose,step.paid⟩,
      fun C => ⟨(z C).1,core C⟩⟩,united,low,?_⟩,diag.move s.toKeep width⟩
    intro F d s η ht cut o' ρ' i' L' a b' z h
    exact united.recycle_code ht cut z h
  rintro ⟨_,a⟩; exact a.critical.start.1 i (Finset.mem_singleton_self _)
end R5KFairCutTrace
