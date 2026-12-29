import R5KFairEscapePath

/-! Moving the common starting world while retaining earlier hits. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairEscape
open R5KFairSimultaneous R5KFairAudit R5KFairAxioms R5KFairCompile R5KLogic R5KLowerGap
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic Function
open R5KWorlds
open R5KLowerRestart.FairRun (X)
variable {F : Set Formula} {B : Body} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {w u v x : World} {i L U q m : ℕ} {f g : X → X} {s : Site} {τ : ℕ → Obj}
  {d : Tree F false true [goal Q]}

structure OnSite (B : Body) (o : OrderD) (ρ : Valuation) (Q : Declared.Order)
    (d : Tree F false true [goal Q]) (i L : ℕ) (w : World) (s : Site) (τ : ℕ → Obj) : Prop where
  mem : s ∈ sites d []
  data : Data F L w (tr τ true s.2) s τ
  obs : Observed B o ρ Q F i L w (tr τ true s.2)
  root : Visit B o ρ Q i L d initial w
  path : History B o ρ Q i L w s τ d [] initial w

theorem OnSite.hit (a : OnSite B o ρ Q d i L w s τ) (pay : Pay w (bank L (fuel L m))) :
    Hit B o ρ Q d i L m w s :=
  ⟨a.mem,w,τ,a.data,a.obs,w,id,still a.obs.1.lose (pay.lower (by unfold bank fuel; omega)),a.root,a.path⟩

theorem project (mem : s ∈ sites d []) (data : Data F U u (tr τ true s.2) s τ)
    (obs : Observed B o ρ Q F i U u (tr τ true s.2)) (z : Visit B o ρ Q i U d initial w)
    (h : History B o ρ Q i U u s τ d [] initial w) (ht : d.height+1 < m) (cuts : d.cuts < m)
    (bud : width Q m ≤ L) (pay : Pay v (bank L (fuel L m))) (loss : Lose o ρ v)
    (low : bank L 1 ≤ q) (high : q ≤ bank U (U+1)) (post : Keep u v q g) :
    (∃ f, Keep w v q f) ∧ OnSite B o ρ Q d i L v s (shift g ∘ τ) := by
  unfold width at bud
  have cap : Cap L [goal Q] := by
    intro A j; obtain rfl := List.mem_singleton.mp j; omega
  obtain ⟨sz,f,k,t,p⟩ := advance d z h cap (by omega) (by omega)
    (pay.lower (by unfold bank fuel; omega)) loss low high post
  rw [fixed_initial] at t p
  have ready := shift_ready data.ready post
  have neg := H.carry obs.2.2.2.1 post (lt_of_lt_of_le (b := bank L 1) (cheap (by
    rw [depth,N.depth_dual,← show (tr id true s.2).map τ = tr τ true s.2 from by rw [tr_map,comp_id],N.depth_map]
    exact sz) 1) low)
  rw [R5KFairCompile.move,N.map_dual,tr_map] at neg
  have fee : Pay v (bank L (L+1)) := pay.lower (by unfold bank fuel; omega)
  have e : (tr id true s.2).map (shift g ∘ τ) = tr (shift g ∘ τ) true s.2 := by rw [tr_map,comp_id]
  have trc := track (B := B) (tr id true s.2) loss fee sz (Nat.lt_succ_of_le sz) ready (by rwa [e])
  rw [e] at trc
  exact ⟨⟨f,k⟩,mem,⟨data.mem,data.base,data.residual,sz,ready,rfl⟩,
    ⟨t.1.toCore,fee,.source _ data.mem data.base _ ready,neg,trc⟩,t,p⟩

def reserve (L m : ℕ) := bank L (fuel L m + 8)

theorem OnSite.transfer (a : OnSite B o ρ Q d i U w s τ) (ht : d.height+1 < m)
    (cuts : d.cuts < m) (bud : width Q m ≤ L) (pay : Pay v (bank L (fuel L m)))
    (loss : Lose o ρ v) (r : reserve L m ≤ bank U (U+1)) (k : Keep w v (reserve L m) g) :
    OnSite B o ρ Q d i L v s (shift g ∘ τ) :=
  (project a.mem a.data a.obs a.root a.path ht cuts bud pay loss
    (by unfold reserve bank fuel; omega) r k).2

theorem reset (a : Started o Q i U (fuel U m) x w) (r : reserve L m ≤ bank U (U+1))
    (len : 5 ≤ L) (loss : Lose o (rank Q) v) (p : Pay v (bank U (U+1)))
    (keep : Keep w v (reserve L m) g) : Started o Q i L (fuel L m) x v := by
  obtain ⟨l,pay,t,f,h,d₁,d₂,core⟩ := a
  unfold reserve bank fuel at r
  have step : Step o (rank Q) w v L (fuel L m + 7) g :=
    ⟨keep,loss,p.lower (by unfold bank fuel; omega)⟩
  refine ⟨l,pay.lower (by unfold bank fuel; omega),t,f,g ∘ h,
    ⟨reduceKeep d₁.toKeep (by unfold bank fuel; omega),d₁.lose,d₁.paid.lower (by unfold bank fuel; omega)⟩,
    ⟨chain (reduceKeep d₂.toKeep (by unfold bank fuel; omega)) keep le_rfl,loss,step.paid⟩,fun B => ?_⟩
  obtain ⟨j,c⟩ := core B
  have z : Core B o (rank Q) Q i L w := ⟨c.lose,len,c.num,c.bad⟩
  exact ⟨j,z.move step⟩

/-- Absorb a complete old run into the second starting step at a smaller width. -/
theorem absorb (mem : s ∈ sites d []) (data : Data F U u (tr τ true s.2) s τ)
    (obs : Observed B o ρ Q F i U u (tr τ true s.2))
    (t : Step o ρ w v U (U+1+m) f) (z : Visit B o ρ Q i U d initial v)
    (path : History B o ρ Q i U u s τ d [] initial v)
    (ht : d.height+1 < m) (cuts : d.cuts < m) (bud : width Q m ≤ L)
    (r : reserve L m ≤ bank U (U+1)) :
    ∃ g, Keep w u (reserve L m) g ∧
      OnSite B o ρ Q d i L u s τ := by
  have pay : Pay u (bank L (fuel L m)) := obs.2.1.lower (le_trans (by unfold reserve bank; omega) r)
  obtain ⟨⟨g,k⟩,j⟩ := project mem data obs z path ht cuts bud pay obs.1.lose
    (by unfold reserve bank fuel; omega) r (stay ..)
  have all := chain (reduceKeep t.toKeep (r.trans (by unfold bank; omega))) k le_rfl
  rw [shift_id,id_comp] at j
  exact ⟨_,all,j⟩
end R5KFairEscape
