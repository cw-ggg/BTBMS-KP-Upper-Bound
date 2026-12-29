import R5KFairSpanPoint

/-! Upgrade a single point obstruction to a uniform additive gain above
any already protected tail. This part uses the original FairCompile game. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairSpan
open R5KLowerGap R5KFairCompile R5KFairAudit R5KWorlds R5KLogic
open R5KLowerRestart.FairRun (graph)
open R5KFairLevels (O)
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic Ordinal
open NumF (least excludes noneLeast)
variable {Q P : Declared.Order} {i j n : ℕ} {o : OrderD} {w : World} {ρ : Valuation}
  {S : List ℕ} {B : Body} {D : ℕ → Prop}

theorem escaped (c : Core B o ρ Q i 5 w) (mark : At B o ρ w true (Segment.first D))
    (pay : Cash w (List.replicate 7 14 ++ S)) : ∃ y, Q.full.lt y i ∧ ¬D y ∧ Bad B o ρ Q y S := by
  change Cash w (14::14::14::14::14::14::14::S) at pay
  obtain ⟨_,_,d,h,n|t⟩ := decidePaid B c.lose pay (a := excludes Q i) (show 4 ≤ 5 by decide)
  · obtain ⟨v,_,r,_,_,ob⟩ := expose d.lose (c.move d).bad
    change ∀ i, ¬At B o ρ v false (excludes Q i) at ob
    exact (ob i (H.carry n r (child (show 4 < 5 by decide)))).elim
  have c1 := c.move d
  obtain ⟨_,_,d',h',n|u⟩ := decidePaid B c1.lose h (a := .imp (least Q i) (.test False))
    (show 3 ≤ 5 by decide)
  · exact (against d'.lose (keepNum d' t (show 4 ≤ 5 by decide)) (c1.move d').num n).elim
  have c2 := c1.move d'
  obtain ⟨_,_,r,k2,no|pos⟩ := decidePaid B c2.lose h' (a := .test False) (Nat.zero_le _)
  case inr => exact (truth r.lose pos).elim
  have c3 := c2.move r
  obtain ⟨_,_,g,k3,neg|yes⟩ := decidePaid B c3.lose k2 (a := least Q i) (show 2 ≤ 5 by decide)
  case inr =>
    exact (against g.lose (keepNum g (keepNum r u (show 3 ≤ 5 by decide)) (show 3 ≤ 5 by decide))
      yes (keepNum g no (Nat.zero_le _))).elim
  obtain ⟨v,_,d4,k4,p⟩ := failPaid (a := least Q i) g.lose k3 (show 2 ≤ 5 by decide) neg
  change ¬∀ y, ¬At B o ρ v false (.imp (.num y) (.test (¬Q.full.lt y i))) at p
  push Not at p
  obtain ⟨y,p⟩ := p
  obtain ⟨u',_,d5,k5,p'⟩ := failPaid (a := .imp (.num y) (.test (¬Q.full.lt y i))) d4.lose k4 (show 1 ≤ 5 by decide) p
  change ¬(At B o ρ u' true (.num y) → ¬At B o ρ u' false (.test (¬Q.full.lt y i))) at p'
  push Not at p'
  obtain ⟨v',_,d6,k6,pos⟩ := failPaid d5.lose k5 (Nat.zero_le _) p'.2
  have out : ¬ D y := by
    intro mem
    have earlier := keepNum d4 (keepNum g (keepNum r (keepNum d' (keepNum d mark (show 2 ≤ 5 by decide))
      (show 2 ≤ 5 by decide)) (show 2 ≤ 5 by decide)) (show 2 ≤ 5 by decide)) (show 2 ≤ 5 by decide)
    obtain ⟨u,_,k,_,_,h⟩ := expose d4.lose earlier
    change ∀ z, ¬At B o ρ u false (.imp (.num z) (.test (¬D z))) at h
    apply h y
    have eq : D y = Q.full.lt y i := propext (iff_of_true mem (not_not.mp pos))
    rw [eq]
    exact H.carry p k (show 4 < 5 by decide)
  have c6 := (((c3.move g).move d4).move d5).move d6
  exact ⟨y,not_not.mp pos,out,v',⟨c6.lose,c6.len,keepNum d6 p'.1 (Nat.zero_le _),c6.bad⟩,k6⟩
theorem answer (c : Core B o ρ Q i 5 w) (t : At B o ρ w false (Segment.reject D j))
    (pay : Cash w (List.replicate 9 14 ++ S)) : ∃ y, Q.full.lt y j ∧ ¬D y ∧ Bad B o ρ Q y S := by
  rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append] at pay
  obtain ⟨u,_,a,k,h⟩ := failPaid (a:=Segment.reject D j) c.lose pay (show 4 ≤ 5 by decide) t
  change ¬(At B o ρ u true (.num j) → ¬At B o ρ u false (.imp (Segment.first D) (.test False))) at h
  push Not at h
  obtain ⟨v,_,b,p,g⟩ := failPaid (a:=.imp (Segment.first D) (.test False)) a.lose k (show 3 ≤ 5 by decide) h.2
  change ¬(At B o ρ v true (Segment.first D) → ¬At B o ρ v false (.test False)) at g
  push Not at g
  exact escaped ⟨b.lose,c.len,keepNum b h.1 (Nat.zero_le _),((c.move a).move b).bad⟩ g.1 p

/-- A fresh support for the target formula is placed above every protected
point. Its failure can therefore be answered without touching the old tail. -/
theorem slice (s : Segment Q P) (m : s.dom i) (cap : 14 ≤ n)
    (no : ¬Charged o n P (s.map i)) (bad : Bad B o ρ Q i ((n+1)::15::S)) :
    ∃ j y, s.dom j ∧ Q.full.lt y j ∧ ¬s.dom y ∧ Bad B o ρ Q y S := by
  obtain ⟨w,c,x,r,_,e,tail⟩ := bad
  obtain ⟨v,f,z,a,u,ct⟩ := freshAt r.1 e (Nat.lt_succ_self n)
  have l := c.lose.down a.lt.le a.same
  have cv : Core B o ρ Q i 5 v := ⟨l,c.len,H.carry c.num a.toKeep (show 1 < n+1 by omega),
    H.carry c.bad a.toKeep (show 11 < n+1 by omega)⟩
  by_contra wrong
  apply no
  refine ⟨s.vals ρ,s.world v,⟨s.lose l,le_rfl,s.numSend m l cv.num,?_⟩,a.paid⟩
  rw [holds]
  refine ⟨z,a.memx,(show 11 ≤ n by omega).trans a.registered,
    R5KFairCompile.lower a.edge (show 11 ≤ n by omega),?_⟩
  intro V g b lv y neg
  obtain ⟨t,p,k,rfl⟩ := s.back l b lv
  by_cases ymem : ∃ j, s.dom j ∧ s.map j = y
  case neg =>
    refine Segment.forced ?_ lv neg
    intro v' loss num _
    exact ymem (s.out loss (member loss num))
  obtain ⟨j,mj,rfl⟩ := ymem
  let pred := fun r => s.dom r ∧ Q.full.lt r j
  have fail : At B o ρ t false (Segment.reject pred j) :=
    s.pullNeg (a:=Segment.reject pred j) (a':=excludes P (s.map j)) rfl
      (s.excludesSend mj (fun _ h => h)) k neg
  have keep := (a.follow p).1
  have core : Core B o ρ Q i 5 t :=
    ⟨k,c.len,H.carry c.num keep (show 1 < n+1 by omega),H.carry c.bad keep (show 11 < n+1 by omega)⟩
  obtain ⟨t',l',cash,move⟩ := refill (B:=B) k (tail.future (ct p)) (show 14 < 15 by decide) 9
  obtain ⟨y',lt,notin,paid⟩ := answer (Q:=Q) (i:=i) (j:=j) (D:=pred) (B:=B)
    ⟨l',c.len,move _ _ core.num (show 1 < 15 by decide),move _ _ core.bad (show 11 < 15 by decide)⟩
    (move _ _ fail (show 10 < 15 by decide)) cash
  exact wrong ⟨j,y',mj,lt,fun h => notin ⟨h,lt⟩,paid⟩

variable {d α : O}

theorem segment (i : ℕ) (lo : d ≤ rank Q i) (hi : rank Q i - d ≤ rank P j) :
    ∃ s : Segment Q P, s.dom i ∧ rank P (s.map i) ≤ rank P j ∧
      ∀ k, s.dom k ↔ d ≤ rank Q k ∧ rank Q k ≤ rank Q i := by
  classical
  letI := Q.full.wo
  letI := P.full.wo
  let D := fun k => d ≤ rank Q k ∧ rank Q k ≤ rank Q i
  have pick (k : ℕ) : ∃ y, D k → d + rank P y = rank Q k := by
    by_cases h : D k
    · have le : rank Q k - d ≤ rank P j := by
        apply (isNormal_add_right d).strictMono.le_iff_le.mp
        rw [Ordinal.add_sub_cancel_of_le h.1]
        exact h.2.trans ((Ordinal.add_sub_cancel_of_le lo).ge.trans
          ((isNormal_add_right d).strictMono.monotone hi))
      obtain ⟨y,t⟩ := typein_surj P.full.lt (le.trans_lt (typein_lt_type P.full.lt j))
      refine ⟨y,fun _ => ?_⟩
      change rank P y = _ at t
      rw [t,Ordinal.add_sub_cancel_of_le h.1]
    exact ⟨0,fun r => (h r).elim⟩
  choose f g using pick
  have mi : D i := ⟨lo,le_rfl⟩
  have le : rank P (f i) ≤ rank P j := by
    apply (isNormal_add_right d).strictMono.le_iff_le.mp
    rw [g i mi]
    exact (Ordinal.add_sub_cancel_of_le lo).ge.trans ((isNormal_add_right d).strictMono.monotone hi)
  refine ⟨⟨D,f,?_,?_⟩,mi,le,fun _ => Iff.rfl⟩
  · intro k mk l ml e
    apply (typein_inj Q.full.lt).mp
    change rank Q k = rank Q l
    rw [← g k mk,← g l ml,e]
  intro k l mk ml e
  apply (typein_lt_typein P.full.lt).mp
  apply (isNormal_add_right d).strictMono.lt_iff_lt.mp
  change d + rank P (f k) < d + rank P (f l)
  rw [g k mk,g l ml]
  exact (typein_lt_typein Q.full.lt).mpr e

def Floor (o : OrderD) (n : ℕ) (α : O) :=
  ∀ ⦃Q i⦄, Charged o n Q i → α ≤ rank Q i

def Earn (B : Body) (o : OrderD) (ρ : Valuation) (Q : Declared.Order)
    (S : List ℕ) (d : O) := ∀ i, Bad B o ρ Q i S → d ≤ rank Q i

structure Gain (o : OrderD) (n : ℕ) (α : O) : Prop where
  cap : 15 ≤ n
  add : ∀ {B ρ Q S d}, Earn B o ρ Q S d → Earn B o ρ Q (n::S) (d + α)

theorem Floor.of_no (no : ¬Charged o n P j) : Floor o n (Order.succ (rank P j)) := by
  intro Q i h
  exact Order.succ_le_iff.mpr (lt_of_not_ge (fun l => no (h.above l)))

/-- One application of the point test gives an additive contribution on
an arbitrary stack. No lower bound on the order type of a source is assumed. -/
theorem Floor.gain (floor : Floor o n α) (cap : 15 ≤ n) (host : α ≤ P.full.otp) :
    Gain o (n+2) α := by
  refine ⟨by omega,?_⟩
  intro B ρ Q S d earn i bad
  letI := Q.full.wo
  letI := P.full.wo
  have lo := earn i (bad.extend (by omega) (show 0 < n+2 by omega) 0)
  by_contra! lt
  have small : rank Q i - d < α := by
    apply (isNormal_add_right d).strictMono.lt_iff_lt.mp
    rwa [Ordinal.add_sub_cancel_of_le lo]
  obtain ⟨j,e⟩ := typein_surj P.full.lt (small.trans_le host)
  change rank P j = _ at e
  obtain ⟨s,mi,le,dom⟩ := segment i lo e.ge
  have no : ¬Charged o n P (s.map i) := fun c => small.not_ge ((floor c).trans (le.trans_eq e))
  have two : Bad B o ρ Q i ((n+1)::15::S) := by
    obtain ⟨v,c,x,m,k,a,y,p,r,b,t⟩ := bad.extend (by omega) (show n+1 < n+2 by omega) 2
    exact ⟨v,c,x,m,k,a,y,p,(show 15 ≤ n+1 by omega).trans r,R5KFairCompile.lower b (by omega),t⟩
  obtain ⟨z,y,mz,l,nm,tail⟩ := slice s mi (by omega) no two
  exact nm ((dom y).mpr ⟨earn _ tail,((typein_lt_typein Q.full.lt).mpr l).le.trans
    ((dom z).mp mz).2⟩)

#print axioms slice
#print axioms Floor.gain
end R5KFairSpan
