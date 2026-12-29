import R5KFairEscapeModels

/-! One and the same world can represent all reachable sites for a fixed finite list of bodies. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairEscape
open R5KFairSimultaneous R5KFairAudit R5KFairAxioms R5KFairCompile R5KLogic R5KLowerGap
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic Function R5KWorlds
open R5KLowerRestart.FairRun (graph)
open scoped Classical
variable {F : Set Formula} {B : Body} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {w u x : World} {i L U m n : ℕ} {s t : Site} {d : Tree F false true [goal Q]}
  {D₀ : Finset Body} {T : Finset Formula}

def pairTest (j : Body × Site) : Query := fun B s _ => B = j.1 ∧ s = j.2

def FullAt (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (d : Tree F false true [goal Q])
    (i L m : ℕ) (w : World) (D₀ : Finset Body) :=
  ∀ B ∈ D₀, ∀ s, Hit B o ρ Q d i L m w s ↔ ∃ τ, OnSite B o ρ Q d i L w s τ

theorem full (h : Saturated o ρ Q d i L m w (D₀ ×ˢ sites d []) pairTest)
    (pay : Pay w (bank L (fuel L m))) : FullAt o ρ Q d i L m w D₀ := by
  intro C j s
  constructor
  · rintro ⟨mem,u,τ,data,obs,path⟩
    obtain ⟨B,t,σ,⟨e,f⟩,run⟩ := h (C,s) (Finset.mem_product.mpr ⟨j,mem⟩)
      ⟨C,s,u,τ,⟨rfl,rfl⟩,mem,data,obs,path⟩
    change B = C at e
    change t = s at f
    subst B t; exact ⟨σ,run⟩
  rintro ⟨τ,run⟩; exact run.hit pay

def extra (d : Tree F false true [goal Q]) (m : ℕ) (D₀ : Finset Body) :=
  (D₀ ×ˢ sites d []).card * charge m + charge m

theorem packed (runs : Runs o Q i) (ht : d.height+1 < m) (cuts : d.cuts < m)
    (bud : width Q m ≤ n) (big : 10 ≤ n) (D₀ : Finset Body)
    {p v : D} (l : p < v) (small : v < graph.a) (e : Edge (bank U (fuel U m + 9)) p.val v.val)
    (room : n + extra d m D₀ ≤ U) :
    ∃ L, n ≤ L ∧ L ≤ U ∧ Edge (bank L (fuel L m + 9)) p.val v.val ∧
      ∃ u, Started o Q i L (fuel L m) (R5KFairAudit.single i p v l) u ∧
        Joint o (rank Q) Q d i L m u ∧ Examples o (rank Q) u ∧ FullAt o (rank Q) Q d i L m u D₀ := by
  unfold extra at room
  obtain ⟨_,a,_⟩ := runs d ht cuts (bud.trans (by omega : n ≤ U)) p v l small e
  let V := n + (D₀ ×ˢ sites d []).card * charge m
  have r : V+charge m ≤ U := by unfold V; omega
  obtain ⟨w,k,g⟩ := together a (by unfold V; omega : 10 ≤ V) (by omega) r
  let init := fun L u => Started o Q i L (fuel L m) (R5KFairAudit.single i p v l) u ∧
    Examples o (rank Q) u ∧ 10 ≤ L
  -- Include the lower width explicitly to preserve the example labels.
  have carry : ∀ {R L w v f}, init R w → reserve L m ≤ bank R (R+1) → n ≤ L →
      Lose o (rank Q) v → Pay v (bank R (R+1)) → Keep w v (reserve L m) f → init L v := by
    intro R L w v f start b j loss pay keep
    exact ⟨reset start.1 b (by omega) loss pay keep,
      start.2.1.move keep (by unfold reserve bank fuel; omega),by omega⟩
  obtain ⟨L,b,h,u,⟨start,ex,_⟩,sat⟩ := saturateFrom (i := i) init
    (show init V w from ⟨k,g,by unfold V; omega⟩) carry ht cuts bud (D₀ ×ˢ sites d [])
    pairTest (fun _ _ _ _ _ _ _ _ _ _ _ t => t) le_rfl
  exact ⟨L,b,by omega,lower e (by unfold bank fuel; omega),u,start,
    started_joint d ht cuts (bud.trans b) start,ex,full sat (paid start)⟩

def PairReturn (o : OrderD) (Q : Declared.Order) (d : Tree F false true [goal Q])
    (i m L : ℕ) (D₀ : Finset Body) (T : Finset Formula) (s t : Site) :=
  10 ≤ L ∧ width Q m ≤ L ∧ ∃ (p v : D) (l : p < v), v < graph.a ∧
    Edge (bank L (fuel L m + 9)) p.val v.val ∧
    ∃ w, Started o Q i L (fuel L m) (R5KFairAudit.single i p v l) w ∧
      Joint o (rank Q) Q d i L m w ∧ Examples o (rank Q) w ∧ FullAt o (rank Q) Q d i L m w D₀ ∧
      Barrier Prod.snd o (rank Q) Q d i L m w T ∧ s.2 ∈ T ∧ t.2 ∈ T ∧
      ∃ τ σ, OnSite body o (rank Q) Q d i L w s τ ∧ OnSite family o (rank Q) Q d i L w t σ

theorem PairReturn.old (r : PairReturn o Q d i m L D₀ T s t) : Return o Q d i m L T s := by
  obtain ⟨_,b,p,v,l,j,e,w,k,_,_,_,a,y,_,_,_,h,_⟩ := r
  exact ⟨b,p,v,l,j,e,w,k,a,y,h.hit (paid k)⟩

theorem recurrent_pair (runs : Runs o Q i) (ht : d.height+1 < m) (cuts : d.cuts < m)
    (D₀ : Finset Body) (old : body ∈ D₀) (new : family ∈ D₀) :
    ∃ T s t, ∀ M, ∃ L ≥ M, PairReturn o Q d i m L D₀ T s t := by
  let S := sites d []
  let U := (S.image Prod.snd).powerset ×ˢ S ×ˢ S
  let P := fun L (j : Finset Formula × Site × Site) => PairReturn o Q d i m L D₀ j.1 j.2.1 j.2.2
  let n := max 10 (width Q m)
  have h : ∀ M ≥ n, ∃ j ∈ U, ∃ L ≥ M, P L j := by
    intro M b
    obtain ⟨p,v,l,j,e⟩ := graph.pair (bank (M + extra d m D₀) (fuel (M + extra d m D₀) m + 9))
    obtain ⟨L,r,_,edge,w,a,z,k,q⟩ := packed runs ht cuts ((le_max_right ..).trans b)
      ((le_max_left ..).trans b) D₀ l j e le_rfl
    obtain ⟨T,u⟩ := z.2 Prod.snd
    obtain ⟨s,sm,hs⟩ := u.standard
    obtain ⟨_,tm,t,rfl,hf⟩ := u.2.covers family (familyClean d)
    obtain ⟨τ,y⟩ := (q _ old s).mp hs
    obtain ⟨σ,x⟩ := (q _ new t).mp hf
    exact ⟨(T,s,t),Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr u.1,
      Finset.mem_product.mpr ⟨hs.1,hf.1⟩⟩,L,r,by unfold n at b; omega,by unfold n at b; omega,
      p,v,l,j,edge,w,a,z,k,q,u,sm,tm,τ,σ,y,x⟩
  obtain ⟨⟨T,s,t⟩,_,g⟩ := frequent U (fun M j => ∃ L ≥ M, P L j) n h
  refine ⟨T,s,t,fun M => ?_⟩
  obtain ⟨_,l,L,r,p⟩ := g M
  exact ⟨L,l.trans r,p⟩

/-- An old singleton hit forces a different indispensable formula on the
same run. The isolating body need not be the old one. -/
theorem split (r : PairReturn o Q d i m L D₀ T s t) (e : s.2 = oneReq) :
    s.2 ≠ t.2 ∧ 2 ≤ T.card ∧ ∃ w B,
      Barrier Prod.snd o (rank Q) Q d i L m w T ∧ Clean B o (rank Q) Q d i L m w ∧
      Marked Prod.snd o (rank Q) Q d i L m w B s.2 ∧
      ∀ y ∈ T, Marked Prod.snd o (rank Q) Q d i L m w B y →
        ¬Marked Prod.snd o (rank Q) Q d i L m w family y := by
  obtain ⟨_,_,_,_,_,_,_,w,_,_,_,_,bar,a,b,_,_,_,h⟩ := r
  have ne : s.2 ≠ t.2 := fun eq => h.familyResidual.2.2 (eq.symm.trans e)
  obtain ⟨B,cl,j,only⟩ := bar.2.isolate _ a
  refine ⟨ne,Finset.one_lt_card.mpr ⟨_,a,_,b,ne⟩,w,B,bar,cl,j,?_⟩
  rintro y l m ⟨_,rfl,_,_,_,data,obs,_⟩
  have eq := (only _ l m).trans e
  have sup : R5KFairFamilies.Supported _ := eq.symm ▸ (show R5KFairFamilies.Supported oneReq from .singletons)
  exact sup.excluded data.ready obs.2.2.2.2
end R5KFairEscape
