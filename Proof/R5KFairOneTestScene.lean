import R5KFairOneTestOldPack
import R5KFairOneTestKeysPack

/-! 两份单数起局，旧侧从本身的估值跑树。 -/
set_option autoImplicit false
noncomputable section
namespace R5KFairOneTest
open R5KLowerGap R5KWorlds R5KFairCompile R5KFairAudit R5KFairSelect R5KFairEscape
open R5KFairSimultaneous R5KLogic OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic
open R5KFairBoundary Ordinal
open R5KFairLevels (O)
open scoped Classical
variable {F : Set Formula} {o : OrderD} {Q : Declared.Order} {ρ : Valuation}
  {i j L m n : ℕ} {d : Tree F false true [goal Q]}

theorem Packed.extensive (p : Packed o ρ Q n i) (l : rank Q j ≤ rank Q i) : rank Q j < ρ j := by
  letI := Q.full.wo
  induction j using Q.full.wo.wf.induction with
  | h j ih =>
    obtain ⟨v,_,a,h⟩ := p.seen j l
    refine lt_of_le_of_lt (le_of_not_gt fun lt => ?_) a
    obtain ⟨y,t,e⟩ := predecessor Q lt
    exact (ih y t (((typein_lt_typein _).mpr t).le.trans l)).not_ge ((h y t).trans_eq e.symm)

theorem Packed.strict (p : Packed o ρ Q n i) (l : rank Q j ≤ rank Q i) {k : ℕ}
    (lt : Q.full.lt k j) : ρ k < ρ j := by
  obtain ⟨_,_,a,h⟩ := p.seen j l
  exact (h _ lt).trans_lt a

structure Start (o : OrderD) (Q : Declared.Order) (n i : ℕ) (ρ : Valuation) : Prop where
  old : ∃ j σ, ∃ w : World, rank Q j ≤ rank Q i ∧ Packed o σ Q (n-6) j ∧ w.A = {j} ∧
    Core emptyB o σ Q j 5 w ∧ Pay w n ∧ ρ = σ ∘ Fold.clip Q j
  keys : ∃ j σ, ∃ v : R5KFairLevels.World, rank Q j ≤ rank Q i ∧ Packed o σ Q (n-6) j ∧
    v.A = {j} ∧ R5KFairLevels.Core FiniteKeys.emptyB o σ Q j 5 v ∧ R5KFairLevels.Pay v n

theorem Start.paid (a : Start o Q n i ρ) : PairAt o n Q i := by
  obtain ⟨_,_,_,l,_,_,c,p,_⟩ := a.old
  obtain ⟨_,_,_,k,_,_,z,r⟩ := a.keys
  exact ⟨R5KFairCheckpoint.Charge.above ⟨_,_,_,z,r⟩ k,R5KFairSpan.Charged.above ⟨_,_,c,p⟩ l⟩

theorem start (a : PairAt o n Q i) (big : 22 ≤ n) : ∃ ρ, Start o Q n i ρ := by
  obtain ⟨σ,w,c,x,h,e⟩ := a.2
  obtain ⟨j,u,v,l,p,d,b,mem,z⟩ := Old.normalize (k:=n-22) (by omega) c h e
  obtain ⟨τ,y,_,s,t,r,g⟩ := FiniteKeys.flatten a.1
  obtain ⟨k,u',v',l',p',d',b',mem',z'⟩ := Keys.normalize (k:=n-22) (by omega) s r g
  rw [show n-22+16=n-6 by omega] at p p'
  exact ⟨_,⟨j,u,v,l,p,b,z,⟨x,mem,by rwa [d]⟩,rfl⟩,
    k,u',v',l',p',b',z',t,mem',by rwa [d']⟩

noncomputable def Origin (o : OrderD) (Q : Declared.Order) (n i : ℕ) (ρ : Valuation) (w : World) :=
  w.A = {i} ∧ Core emptyB o ρ Q i 5 w ∧ Pay w n ∧ Fold.Flat Q i ρ ∧
  ∃ j σ, rank Q j ≤ rank Q i ∧ Packed o σ Q (n-6) j ∧ ρ = σ ∘ Fold.clip Q j ∧
    Core emptyB o σ Q j 5 {w with A := {j}}

theorem Start.fold (h : Start o Q n i ρ) : ∃ w, Origin o Q n i ρ w := by
  obtain ⟨j,σ,w,l,p,b,c,z,rfl⟩ := h.old
  have flat : Fold.Flat Q j (σ ∘ Fold.clip Q j) := by
    intro k g; simp [Fold.clip,g.not_gt]
  let v := {w with A := {i}}
  have fix : Fold.world Q j v = w := by
    have f : Fold.clip Q j i = j := if_neg l.not_gt
    unfold Fold.world v
    simp only [Finset.image_singleton,f,← b]
  have loss : Lose o (σ ∘ Fold.clip Q j) v := by
    intro k a
    obtain rfl := Finset.mem_singleton.mp (show k ∈ ({i} : Finset ℕ) from a)
    rw [flat _ l,Function.comp_apply,Fold.fixed le_rfl]
    exact c.lose j (member c.lose c.num)
  have num : At emptyB o (σ ∘ Fold.clip Q j) v true (.num i) := by
    obtain ⟨x,m,y,r,_⟩ := holds.mp c.num
    exact holds.mpr ⟨x,m,y,r,fun _ _ u _ => u.nums (Finset.mem_singleton_self i)⟩
  have u : Core emptyB o (σ ∘ Fold.clip Q j) Q i 5 v :=
    ⟨loss,le_rfl,num,Fold.bad p.upper loss (by rw [fix]; exact c.bad)⟩
  have back : {v with A := {j}} = w := by unfold v; rw [← b]
  exact ⟨v,rfl,u,z,fun k g => (flat k (l.trans g)).trans (flat i l).symm,j,σ,l,p,rfl,back.symm ▸ c⟩

section
open R5KFairLevels (World Core Pay At Lose member holds)
open FiniteKeys (emptyB)
noncomputable def KeyOrigin (o : OrderD) (Q : Declared.Order) (n i : ℕ) (ρ : Valuation) (w : R5KFairLevels.World) :=
  w.A = {i} ∧ Core emptyB o ρ Q i 5 w ∧ Pay w n ∧ Fold.Flat Q i ρ ∧
  ∃ j σ, rank Q j ≤ rank Q i ∧ Packed o σ Q (n-6) j ∧ ρ = σ ∘ Fold.clip Q j ∧
    Core emptyB o σ Q j 5 {w with A := {j}}

theorem Start.keyFold (h : Start o Q n i ρ) : ∃ τ w, KeyOrigin o Q n i τ w := by
  obtain ⟨j,σ,w,l,p,b,c,z⟩ := h.keys
  have flat : Fold.Flat Q j (σ ∘ Fold.clip Q j) := by
    intro k g; simp [Fold.clip,g.not_gt]
  let v := {w with A := {i}}
  have fix : FiniteKeys.world Q j v = w := by
    have f : Fold.clip Q j i = j := if_neg l.not_gt
    unfold FiniteKeys.world v
    simp only [Finset.image_singleton,f,← b]
  have loss : Lose o (σ ∘ Fold.clip Q j) v := by
    intro k a
    obtain rfl := Finset.mem_singleton.mp (show k ∈ ({i} : Finset ℕ) from a)
    rw [flat _ l,Function.comp_apply,Fold.fixed le_rfl]
    exact c.lose j (member c.lose c.num)
  have num : At emptyB o (σ ∘ Fold.clip Q j) v true (.num i) := by
    obtain ⟨x,m,y,r,_⟩ := holds.mp c.num
    exact holds.mpr ⟨x,m,y,r,fun _ _ u _ => u.nums (Finset.mem_singleton_self i)⟩
  have u : Core emptyB o (σ ∘ Fold.clip Q j) Q i 5 v :=
    ⟨loss,le_rfl,num,FiniteKeys.bad p.upper loss (by rw [fix]; exact c.bad)⟩
  have back : {v with A := {j}} = w := by unfold v; rw [← b]
  exact ⟨_,v,rfl,u,z,fun k g => (flat k (l.trans g)).trans (flat i l).symm,j,σ,l,p,rfl,back.symm ▸ c⟩

theorem KeyOrigin.all {v : R5KFairLevels.World} (a : KeyOrigin o Q n i ρ v) :
    ∀ S : Finset ℕ, Tail Q i S → ∀ j ∈ insert i S,
      Core emptyB o ρ Q j 5 (FiniteKeys.extend v S) := by
  intro S sub j mem
  have c := FiniteKeys.install a.2.1 a.2.2.2.1 S sub
  obtain ⟨y,k,r,e,_⟩ := holds.mp c.num
  have m : j ∈ (FiniteKeys.extend v S).A := by
    rcases Finset.mem_insert.mp mem with rfl|t
    · exact member c.lose c.num
    exact Finset.mem_union_right _ t
  exact ⟨c.lose,c.len,holds.mpr ⟨y,k,r,e,fun _ _ z _ => z.nums m⟩,c.bad⟩
end

noncomputable def FromOrigin (o : OrderD) (Q : Declared.Order) (n i : ℕ) (ρ : Valuation) (w : World) :=
  (∃ u f, Origin o Q n i ρ u ∧ Pass o ρ u w (n-1) f) ∧ ∃ τ v, KeyOrigin o Q n i τ v

/-- 旧侧的同一估值先于任意有限任务批。 -/
theorem run {T : Finset (Task F Q)} (a : Start o Q n i ρ)
    (fit : ∀ t ∈ T, Fits m t) (budget : width Q m ≤ L) (price : bank L (fuel L m) < n) :
    ∃ w, Live o Q ⟨i,m,L,n,ρ,w⟩ ∧ FromOrigin o Q n i ρ w ∧ (∀ u g, Pass o ρ w u (n-1) g → Blocked o ρ Q T i L m u) ∧
      ∀ t ∈ T, ∃ s ∈ sites t.1 [], Played o t ⟨i,m,L,n,ρ,w⟩ s := by
  obtain ⟨w,old⟩ := a.fold
  obtain ⟨τ,y,new⟩ := a.keyFold
  have c := old.2.1
  have p := old.2.2.1
  have flat := old.2.2.2.1
  have z : Core emptyB o ρ Q i L w := ⟨c.lose,by unfold width at budget; omega,c.num,c.bad⟩
  obtain ⟨v,f,k,r⟩ := block fit budget (q:=n-1) (by omega) z (p.lower (by omega))
  have b := r _ _ (same k.lose k.paid)
  have h : Live o Q ⟨i,m,L,n,ρ,v⟩ := ⟨budget,price,⟨τ,y,new.2.2.2.1,new.2.2.1,new.all⟩,flat,k.paid,b.common⟩
  refine ⟨v,h,⟨⟨w,f,old,k⟩,τ,y,new⟩,r,fun t j => ?_⟩
  obtain ⟨s,e,k⟩ := mark budget b j
  exact ⟨s,e,play h (fit t j) k⟩

noncomputable abbrev price (m L : ℕ) := bank L (fuel L m)+1

noncomputable def Trial (o : OrderD) (d : Tree F false true [goal Q]) (i m L : ℕ) :=
  ∃ ρ w, Start o Q (price m L) i ρ ∧ Live o Q ⟨i,m,L,price m L,ρ,w⟩ ∧
    FromOrigin o Q (price m L) i ρ w ∧
    ∃ s ∈ sites d [], ∃ t ∈ sites d [], ∃ τ σ,
      OnSite param o ρ Q d i L w s τ ∧ Shared param o ρ Q d i L w s τ ∧
      Shared reg o ρ Q d i L w t σ ∧ Regular.Outcome t.2 σ

theorem trial_iff (fit : d.height+1 < m ∧ d.cuts < m) (b : width Q m ≤ L) :
    Trial o d i m L ↔ PairAt o (price m L) Q i := by
  constructor
  · rintro ⟨_,_,a,_⟩; exact a.paid
  intro a
  have f : ∀ t ∈ ({(d,param),(d,reg)} : Finset (Task F Q)), Fits m t := by
    intro t j
    rcases Finset.mem_insert.mp j with rfl|k
    · exact fit
    obtain rfl := Finset.mem_singleton.mp k
    exact fit
  obtain ⟨ρ,u⟩ := start a (by unfold price bank fuel; unfold width at b; omega)
  obtain ⟨w,k,orig,_,g⟩ := run u f b (Nat.lt_succ_self _)
  obtain ⟨s,c,p⟩ := g (d,param) (by simp)
  obtain ⟨t,l,r⟩ := g (d,reg) (by simp)
  obtain ⟨τ,site,y⟩ := p.guarded (paramClean d _)
  obtain ⟨σ,z,out⟩ := r.regular rfl
  exact ⟨ρ,w,u,k,orig,s,c,t,l,τ,σ,site,y,z,out⟩

theorem Trial.fails (a : Trial o d i m L) : ¬Rebut o d i m L := by
  obtain ⟨ρ,w,_,h,_,s,k,t,l,τ,σ,p,y,z,out⟩ := a
  intro r
  obtain ⟨S,sub,j,mem,no⟩ := r _ h rfl rfl rfl rfl s k t l τ σ p z.1 out
  exact no ⟨y.2 S sub j mem,z.2 S sub j mem⟩

#print axioms trial_iff
end R5KFairOneTest
