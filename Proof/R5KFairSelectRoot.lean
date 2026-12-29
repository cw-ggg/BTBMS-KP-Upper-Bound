import R5KFairSelectWalk

/-! Both exits have a witness starting and ending at the last world. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairSelect
open R5KFairEscape R5KFairSimultaneous R5KFairAudit R5KFairCompile R5KLogic R5KLowerGap
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic Function
open R5KLowerRestart.FairRun (X)
open OmegaY.PTO.Gap.Reduct
variable {F : Set Formula} {B : Body} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {w u v : World} {i L q m n : ℕ} {f g : X → X} {d : Tree F false true [goal Q]}

def Clash (B : Body) (o : OrderD) (ρ : Valuation) (Q : Declared.Order)
    (d : Tree F false true [goal Q]) (i L : ℕ) (w : World) :=
  LocalWalk B o ρ Q i L d initial w ∨
    (Yes B o ρ w ((goal Q).map initial) ∧ readout B o ρ Q w)

theorem root (d : Tree F false true [goal Q]) (ht : d.height+1 < m) (cuts : d.cuts < m)
    (budget : width Q m ≤ L) (room : bank L (fuel L m) ≤ q)
    (z : Core B o ρ Q i L w) (cash : Funds w q (n+m)) :
    ∃ v f, Pass o ρ w v q f ∧ Funds v q n ∧ ∀ u g, Pass o ρ v u q g → Clash B o ρ Q d i L u := by
  have cap : (goal Q).depth ≤ L := by unfold R5KFairCompile.width at budget; omega
  have price : bank L 1 ≤ q := by unfold bank fuel at *; omega
  have t := cash.lower (show n+(m-1)+1 ≤ n+m by omega)
  obtain ⟨v,f,h,p,t|t⟩ := choose B z.lose t (A := (goal Q).map initial)
    (by rw [N.depth_map]; unfold bank at *; omega)
  · rw [N.map_map,fixed_initial] at t
    obtain ⟨P,e,s⟩ := goal_form Q
    have keep (u : World) (g : X → X) (k : Pass o ρ v u q g) : Yes B o ρ u ((goal Q).map initial) := by
      have a := H.carry t k.toKeep ((cheap (by rw [depth,N.depth_map]; exact cap) 1).trans_le price)
      rw [move,N.map_map,fixed_initial] at a; exact a
    rw [e,N.map] at t
    rw [e,N.depth] at cap
    have no : No B o ρ v (.quant false (P.map (Option.map initial)).dual) := by
      rwa [No,N.dual,N.dual_dual]
    obtain ⟨u,g,r,rem,x,a,y⟩ := every h.lose (p.lower (show n+1 ≤ n+(m-1) by omega)) no
      (by simpa [N.depth] using cap) price
    have y' : Yes B o ρ u (P.map (R5KLogic.extend initial x)) := by
      rw [extend_inst]
      simp only [No,N.map_dual,N.map_map,Option.map_comp_map,fixed_initial] at y
      simpa only [N.inst,N.map_dual,N.dual_dual] using y
    refine ⟨_,_,join h r,rem,fun b j next => .inr ⟨keep _ _ (join r next),
      P,shift j x,e,s,available next.toKeep a,?_,?_⟩⟩
    · have k := H.carry y' next.toKeep ((cheap (L := L) (by rw [depth,N.depth_map]; omega) 1).trans_le price)
      have eq : shift j ∘ R5KLogic.extend initial x = R5KLogic.extend initial (shift j x) := by
        funext t; cases t <;> rfl
      rw [move,N.map_map,eq] at k; exact k
    intro V
    obtain ⟨P',eq',_,same⟩ := goal_witness V Q initial
    rw [e] at eq'; cases eq'
    rw [N.holds_map,id_comp,← same]
  rw [N.map_map,fixed_initial] at t
  have st : State B o ρ Q i L v initial false true [goal Q] := by
    refine ⟨z.move (asStep h price),(fun _ _ j => by cases j),rfl,rfl,?_,?_⟩
    · intro A r; obtain rfl := List.mem_singleton.mp r; exact cap
    intro A r; obtain rfl := List.mem_singleton.mp r; exact t
  obtain ⟨u,g,j,c,k⟩ := walk d (by unfold R5KFairCompile.width at budget; omega) st
    (by unfold bank fuel at *; omega) (p.lower (show n+d.height ≤ n+(m-1) by omega))
  refine ⟨_,_,join h j,c,fun b y next => .inl ?_⟩
  simpa only [fixed_initial] using k b y next

/-- The guard is needed only for observations reached at the starting world. -/
def LocalGuard (B : Body) (o : OrderD) (ρ : Valuation) (Q : Declared.Order)
    (d : Tree F false true [goal Q]) (i L m : ℕ) (w : World) :=
  ∀ A, Observed B o ρ Q F i L w A → Reach B o ρ Q d i L m w w A → Guard Q F w A

theorem Clash.hit (h : Clash B o ρ Q d i L w) (z : Core B o ρ Q i L w)
    (pay : Pay w (bank L (fuel L m))) (budget : width Q m ≤ L)
    (ok : LocalGuard B o ρ Q d i L m w) : ∃ s τ, OnSite B o ρ Q d i L w s τ := by
  have first := still z.lose (pay.lower (show bank L (L+1+m) ≤ _ by unfold fuel bank; omega))
  rcases h with ⟨A,obs,v,t⟩|⟨y,P,x,e,s,a,b,r⟩
  · have guard := ok A obs ⟨_,_,first,.inr ⟨v,t⟩⟩
    obtain ⟨j,l,τ,data,path⟩ := extract d guard [] v t
    obtain rfl := data.eq
    exact ⟨_,_,l,data,obs,v,path⟩
  have cap : P.dual.depth ≤ L := by unfold R5KFairCompile.width at budget; rw [e,N.depth] at budget; rw [N.depth_dual]; omega
  have p : Pay w (bank L (L+1)) := pay.lower (by unfold bank fuel; omega)
  have n : No B o ρ w (P.dual.map (R5KLogic.extend initial x)) := by rwa [No,N.map_dual,N.dual_dual]
  have obs : Observed B o ρ Q F i L w (P.dual.map (R5KLogic.extend initial x)) := by
    refine ⟨z,p,.root P x e s a,n,track _ z.lose p cap (Nat.lt_succ_of_le cap) ?_ n⟩
    intro j; cases j with
    | none => exact a
    | some i => intro _ h; cases h
  have t := ok _ obs ⟨_,_,first,.inl ⟨y,id,still z.lose p,P,x,e,s,a,b,rfl,r⟩⟩
  exact (t.root P x e s a rfl).elim
end R5KFairSelect
