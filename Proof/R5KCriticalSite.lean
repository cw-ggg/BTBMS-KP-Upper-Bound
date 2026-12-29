import R5KCriticalPrice

/-! 原端点原价安装两种闭代入图式。 -/
set_option autoImplicit false
noncomputable section
namespace R5KCritical
open R5KLowerGap R5KWorlds R5KFairCompile R5KFairAudit R5KFairSelect R5KFairSimultaneous
open R5KLogic OneY.PairPTO.ACA.Second R4Logic OmegaY.PTO.Gap Ordinal
open R5KFairSpan (Charged)
open R5KFairBoundary.Fold (Flat)
open R5KFairCutTrace (Scene Diagram)
open R5KFairMobileUnion (Floor minimize_pass)
open R5KFairEscape (reserve)
open R5KLowerRestart.FairRun (X)
variable {o : OrderD} {Q : Declared.Order} {i L m n : ℕ} {ρ : Valuation} {w v : World}

/-- 原名单和反射准备的名单都嵌入新世界，端点、数表均不动。 -/
theorem unite (d : v.d = w.d) (a : v.A = w.A) (n : ℕ) :
    ∃ u : World, u.d = w.d ∧ u.A = w.A ∧ Keep w u n id ∧ Keep v u n id := by
  let u : World := ⟨w.d,w.S ∪ v.S,by
    intro x j
    rcases Finset.mem_union.mp j with k|k
    · exact w.below _ k
    rw [← d]; exact v.below _ k,w.A,max w.L v.L⟩
  exact ⟨u,rfl,rfl,⟨⟨fun h => Finset.mem_union_left _ h.1,fun _ _ l => l,fun _ => le_rfl,
    Finset.Subset.refl _,le_max_left ..,fun _ _ _ e => e⟩,fun _ _ _ e => e⟩,
    ⟨⟨fun h => Finset.mem_union_right _ h.1,fun _ _ l => l,fun _ => le_rfl,
    a.subset,le_max_right ..,fun _ _ _ e => e⟩,fun _ _ _ e => by rw [d] at e; exact e⟩⟩

open R5KFairMobilePairs (out body U)
local notation "price" => R5KFairOneTest.price
open R5KFairRepair (Pinned Split)
open R5KFairLevels (O)
variable {q j : ℕ} {F : Set Formula} {d : Tree F false true [goal Q]} {s : Site}
  {η : ℕ → U} {p : Formula} {x : U} {μ ξ ν : ℕ → O}

/-- 任意原付款点，名单扩张后不必损失一档来装图式。 -/
theorem install (b : bank L (L+1) < n) (c : Core emptyB o ρ Q i 5 w) (a : Pay w n)
    (len : 5 ≤ L) : ∃ v, v.d = w.d ∧ v.A = w.A ∧ Pass o ρ w v n id ∧ Diagram o ρ L v ∧
      R5KFairMobileUnion.Diagram o ρ L v ∧ Core emptyB o ρ Q i 5 v := by
  obtain ⟨y,m,e⟩ := a
  have cap : 16 ≤ bank L (L+1) := by unfold bank; omega
  obtain ⟨u,d,r,_,_,my,k,after⟩ := Old.prepare 0 b m e cap c
  have edge : Edge n y u.d.val := by rwa [d]
  have paid {t g} (h : Future u t y g) (l : Lose o ρ t) : Pay t (bank L (L+1)) := by
    obtain ⟨z,j,_,f,_⟩ := (after h l).2.2.2
    exact ⟨z,j.1,f⟩
  have diag : Diagram o ρ L u := by
    constructor
    intro β D η j h
    have small := (cheap (t := .src (D.map (out η))) (by rw [depth,N.depth_map]; exact j) (L+1)).le.trans b.le
    refine holds.mpr ⟨y,my,small.trans k,lower edge small,?_⟩
    intro t g f l
    rw [R5KFairCompile.move,N.map_map,show shift g ∘ out η = out η from rfl]
    exact R5KFairCutTrace.mobile_duty l (paid f l) j h
  have old : R5KFairMobileUnion.Diagram o ρ L u := by
    constructor
    · intro β D η j h
      have small := (cheap (t := .src (D.map (R5KFairMobileUnion.code η))) (by rw [depth,N.depth_map]; exact j) (L+1)).le.trans b.le
      refine holds.mpr ⟨y,my,small.trans k,lower edge small,?_⟩
      intro t g f l
      rw [R5KFairCompile.move,N.map_map,show shift g ∘ R5KFairMobileUnion.code η = R5KFairMobileUnion.code η from rfl]
      exact R5KFairMobileUnion.mobile_duty l (paid f l) j h
    intro C β D η j h
    have small := (cheap (t := .src (D.map (atom ∘ η))) (by rw [depth,N.depth_map]; exact j) (L+1)).le.trans b.le
    refine holds.mpr ⟨y,my,small.trans k,lower edge small,?_⟩
    intro t g f l
    rw [R5KFairCompile.move,N.map_map,show shift g ∘ atom ∘ η = atom ∘ η from rfl]
    exact R5KFairMobileUnion.columns_duty C l (paid f l) j (by intro _ _ a; cases a) h
  obtain ⟨v,dv,av,h,g⟩ := unite d r n
  have loss := c.lose.down dv.le av
  have room : bank L 0 ≤ n := by unfold bank at *; omega
  exact ⟨v,dv,av,⟨h,loss,y,h.mem (whole m),by rwa [dv]⟩,diag.move g room,old.move g room,
    loss,le_rfl,H.carry c.num h (show 1 < n by omega),H.carry c.bad h (show 11 < n by omega)⟩

/-- 修复场景的最后一档损失可以去掉。 -/
theorem scene_iff (b : width Q m ≤ L) : Charged o (reserve L m) Q i ↔
    ∃ ρ v, Flat Q i ρ ∧ Scene o ρ Q i L m v := by
  constructor
  · intro h
    obtain ⟨ρ,w,t,c,p⟩ := R5KFairBoundary.Fold.flatten h
    obtain ⟨_,_,_,a,d,j,r⟩ := install (L:=L) (by unfold reserve bank fuel; omega) c p
      (by unfold width at b; omega)
    obtain ⟨v,g,s,low⟩ := minimize_pass r.lose a.paid
    have room : bank L 0 ≤ reserve L m := by unfold reserve bank; omega
    have u : Core emptyB o ρ Q i L v := ⟨s.lose,by unfold width at b; omega,
      H.carry r.num s.toKeep (show 1 < reserve L m by unfold reserve bank fuel; omega),
      H.carry r.bad s.toKeep (show 11 < reserve L m by unfold reserve bank fuel; omega)⟩
    exact ⟨ρ,v,t,⟨⟨s.paid.lower (by unfold reserve bank fuel; omega),fun B => switch B u⟩,
      j.move s.toKeep room,b⟩,low,d.move s.toKeep room⟩
  rintro ⟨_,_,_,a⟩; exact R5KFairRepair.charge a

/-- 在原地址重放，保留现场付款和全图式供再下一步搬运。 -/
structure Seen (o : OrderD) (ρ : Valuation) (d : Tree F false true [goal Q])
    (s : Site) (η : ℕ → U) (L n i : ℕ) (w : World) : Prop where
  paid : Pay w n
  core : Core emptyB o ρ Q i 5 w
  diag : Diagram o ρ L w
  actual : Actual body o ρ Q d i L w s (out η)

theorem seen (pin : Pinned d s η p x) (ht : d.height+1 < m) (cut : d.cuts < m)
    (b : width Q m ≤ L) (a : price m L ≤ n) (c : Core emptyB o ρ Q i 5 w)
    (pay : Pay w n) (diag : Diagram o ρ L w) : Seen o ρ d s η L n i w := by
  have core : Core emptyB o ρ Q i L w := ⟨c.lose,by unfold width at b; omega,c.num,c.bad⟩
  have fee : Pay w (bank L (L+1+d.height+1)) := pay.lower (by unfold R5KFairOneTest.price bank fuel at *; omega)
  unfold width at b
  exact ⟨pay,c,diag,R5KFairCutTrace.replay diag (switch body core) pin.choice.path.path
    (by omega) (by omega) fee⟩

def Descend (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (q N : ℕ) (w v : World) (y : ℕ) :=
  Old.Road o ρ w q N v 0 ∧ First o ρ Q v.d y

variable {α β : O}
theorem descend (pin : Pinned d s η p x) (ht : d.height+1 < m) (cut : d.cuts < m)
    (b : width Q m ≤ L) (a : price m L ≤ q) (lt : q < n) (h : Seen o ρ d s η L n i w)
    (f : R5KFairSpan.Floor o n α) (N : ℕ) :
    Spread Q i α (fun y => ∃ v, Descend o ρ Q q N w v y ∧ Seen o ρ d s η L q y v) := by
  have cap : 16 ≤ q := by unfold width at b; unfold R5KFairOneTest.price bank fuel at a; omega
  obtain ⟨g,r,k⟩ := Old.fan N lt cap h.core h.paid f
  refine ⟨g,r,fun z => ?_⟩
  obtain ⟨l,t,v,road,first,c⟩ := k z
  obtain ⟨_,keep⟩ := road.1
  obtain ⟨y,m,_,e,_⟩ := road.2.2.2
  exact ⟨l,t,v,⟨road,first⟩,seen pin ht cut b a c ⟨y,m.1,e⟩
    (h.diag.move keep (by unfold R5KFairOneTest.price bank at *; omega))⟩

/-- 三个相邻预算，最高档在起付端点的同价可达集取极小。
    每档保留同一地址，见证世界随分支更新。 -/
def Three (o : OrderD) (d : Tree F false true [goal Q]) (s : Site) (η : ℕ → U)
    (i L q : ℕ) (α β : O) :=
  ∃ ρ w, Flat Q i ρ ∧ Floor o ρ (q+2) w ∧ Seen o ρ d s η L (q+2) i w ∧
    ∀ N, Spread Q i α (fun y => ∃ v, Descend o ρ Q (q+1) N w v y ∧ Seen o ρ d s η L (q+1) y v ∧
      ∀ M, Spread Q y β (fun z => ∃ u, Descend o ρ Q q M v u z ∧ Seen o ρ d s η L q z u))

theorem three_iff (pin : Pinned d s η p x) (ht : d.height+1 < m) (cut : d.cuts < m)
    (b : width Q m ≤ L) (eq : price m L = q) (f : R5KFairSpan.Floor o (q+2) α)
    (g : R5KFairSpan.Floor o (q+1) β) : Three o d s η i L q α β ↔ Charged o (q+2) Q i := by
  constructor
  · rintro ⟨_,_,_,_,r,_⟩; exact ⟨_,_,r.core,r.paid⟩
  intro h
  obtain ⟨ρ,w,t,c,p⟩ := R5KFairBoundary.Fold.flatten h
  obtain ⟨_,_,_,a,dg,_,r⟩ := install (L:=L) (by unfold R5KFairOneTest.price bank fuel at *; omega) c p
    (by unfold width at b; omega)
  obtain ⟨v,_,u,low⟩ := minimize_pass r.lose a.paid
  have cap : 16 ≤ q := by unfold width at b; unfold R5KFairOneTest.price bank fuel at eq; omega
  have c' : Core emptyB o ρ Q i 5 v := ⟨u.lose,le_rfl,
    H.carry r.num u.toKeep (show 1 < q+2 by omega),H.carry r.bad u.toKeep (show 11 < q+2 by omega)⟩
  have root := seen pin ht cut b (by omega) c' u.paid
    (dg.move u.toKeep (by unfold R5KFairOneTest.price bank at *; omega))
  refine ⟨ρ,v,t,low,root,fun N => ?_⟩
  obtain ⟨y,l,k⟩ := descend (q:=q+1) pin ht cut b (by omega) (by omega) root f N
  refine ⟨y,l,fun z => ?_⟩
  obtain ⟨j,m,v',r',t'⟩ := k z
  exact ⟨j,m,v',r',t',descend pin ht cut b eq.le (Nat.lt_succ_self _) t' g⟩

namespace Keys
open R5KFairLevels (World Core Pay)
open R5KFairBoundary 
open R5KFairCheckpoint (Charge)

def Three (o : OrderD) (Q : Declared.Order) (i q : ℕ) (α β : O) :=
  ∃ ρ w, Flat Q i ρ ∧ R5KFairLevels.Core FiniteKeys.emptyB o ρ Q i 5 w ∧ R5KFairLevels.Pay w (q+2) ∧
    ∀ N, Spread Q i α (fun y => ∃ v, Road o ρ w (q+1) N v 0 ∧ First o ρ Q v.d y ∧
      R5KFairLevels.Core FiniteKeys.emptyB o ρ Q y 5 v ∧
      ∀ M, Spread Q y β (Branch FiniteKeys.emptyB o ρ Q v q M))

theorem three_iff (cap : 16 ≤ q) (f : R5KFairBoundary.Floor o (q+2) α)
    (g : R5KFairBoundary.Floor o (q+1) β) : Three o Q i q α β ↔ Charge o (q+2) Q i := by
  constructor
  · rintro ⟨_,_,_,c,p,_⟩; exact ⟨_,_,_,c,p⟩
  intro h
  obtain ⟨ρ,w,t,c,p⟩ := FiniteKeys.flatten h
  refine ⟨ρ,w,t,c,p,fun N => ?_⟩
  obtain ⟨y,l,k⟩ := fan N (q:=q+1) (by omega) (by omega) c p f
  refine ⟨y,l,fun z => ?_⟩
  obtain ⟨j,m,v,r,u,t⟩ := k z
  obtain ⟨a,b,_,ed,_⟩ := r.2.2.2
  exact ⟨j,m,v,r,u,t,fun M => fan M (Nat.lt_succ_self _) cap t ⟨a,b.1,ed⟩ g⟩
end Keys
end R5KCritical
