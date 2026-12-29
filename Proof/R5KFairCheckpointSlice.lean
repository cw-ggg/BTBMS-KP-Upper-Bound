import R5KFairCheckpointMap

/-! Interval escape with arbitrary protected keys, adapting FairSpan.slice.
The force conclusion will be usable on every closed price. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairCheckpoint
open R5KLowerGap R5KFairLevels R5KWorlds Ordinal OmegaY.PTO.Gap BTBMS
open R5KFairCompile (OrderD child fee lower Edge)
open NumF (least excludes noneLeast)
open R5KFairSpan (Segment)

def Charge (o : OrderD) (n : ℕ) (Q : Declared.Order) (i : ℕ) :=
  ∃ B ρ w, Core B o ρ Q i 5 w ∧ Pay w n

variable {Q P : Declared.Order} {i j n : ℕ} {o : OrderD} {w : World} {ρ : Valuation}
  {S : List Key} {B : Body} {D : ℕ → Prop}

theorem escaped (c : Core B o ρ Q i 5 w) (mark : At B o ρ w true (Segment.first D))
    (pay : Cash w (List.replicate 7 (J 14) ++ S)) : ∃ y, Q.full.lt y i ∧ ¬D y ∧ Bad B o ρ Q y S := by
  change Cash w (J 14::J 14::J 14::J 14::J 14::J 14::J 14::S) at pay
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
    (pay : Cash w (List.replicate 9 (J 14) ++ S)) : ∃ y, Q.full.lt y j ∧ ¬D y ∧ Bad B o ρ Q y S := by
  rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append] at pay
  obtain ⟨u,_,a,k,h⟩ := failPaid (a:=Segment.reject D j) c.lose pay (show 4 ≤ 5 by decide) t
  change ¬(At B o ρ u true (.num j) → ¬At B o ρ u false (.imp (Segment.first D) (.test False))) at h
  push Not at h
  obtain ⟨v,_,b,p,g⟩ := failPaid (a:=.imp (Segment.first D) (.test False)) a.lose k (show 3 ≤ 5 by decide) h.2
  change ¬(At B o ρ v true (Segment.first D) → ¬At B o ρ v false (.test False)) at g
  push Not at g
  exact escaped ⟨b.lose,c.len,keepNum b h.1 (Nat.zero_le _),((c.move a).move b).bad⟩ g.1 p

theorem refill (l : Lose o ρ w) (pay : Cash w (J (n+1)::S)) (cap : 14 ≤ n) :
    ∃ v, Lose o ρ v ∧ Cash v (List.replicate 9 (J 14) ++ S) ∧
      ∀ b a, At B o ρ w b a → fee (.num b a) < 14 → At B o ρ v b a := by
  obtain ⟨x,m,_,e,tail⟩ := pay
  have lt : 14 < n+1 := by omega
  obtain ⟨u,f,k,t,d,a,r⟩ := reflect (q:=14) m.1 e (prices.monotone lt.le) {J 14}
  have ed : Edge (n+1) u.d.val w.d.val := by rwa [d]
  obtain ⟨v,g,eq,same,paid⟩ := replicate ed (d.trans_lt m.2) (prices lt) (lower ed lt.le)
    (r (Finset.mem_singleton_self _)) (tail.future t) 9
  refine ⟨v,l.down (eq.le.trans t.lt.le) (same.trans a),paid,?_⟩
  intro b A h cheap
  exact H.carry (t:=.num b A) (H.carry h k cheap) g cheap

/-- A fresh support for the target formula is placed above every protected
point. Its failure can therefore be answered without touching the old tail. -/
theorem slice (s : Map Q P) (m : s.dom i) (cap : 14 ≤ n)
    (no : ¬Charge o n P (s.map i)) (bad : Bad B o ρ Q i (J (n+1)::J (n+1)::S)) :
    ∃ j y, s.dom j ∧ Q.full.lt y j ∧ ¬s.dom y ∧ Bad B o ρ Q y S := by
  obtain ⟨w,c,x,r,_,e,tail⟩ := bad
  obtain ⟨v,f,z,a,u,ct⟩ := freshAt r.1 e (Nat.lt_succ_self n)
  have l := c.lose.down a.lt.le a.same
  have cv : Core B o ρ Q i 5 v := ⟨l,c.len,H.carry c.num a.toKeep (show 1 < n+1 by omega),
    H.carry c.bad a.toKeep (show 11 < n+1 by omega)⟩
  by_contra wrong
  apply no
  refine ⟨B,s.vals ρ,s.world v,⟨s.lose l,le_rfl,s.numSend m l cv.num,?_⟩,a.paid⟩
  rw [holds]
  refine ⟨z,a.memx,a.registered _ (show 11 ≤ n by omega),
    R5KFairCompile.lower a.edge (show 11 ≤ n by omega),?_⟩
  intro V g b lv y neg
  obtain ⟨t,p,k,rfl⟩ := s.back l b lv
  by_cases ymem : ∃ j, s.dom j ∧ s.map j = y
  case neg =>
    refine Map.forced ?_ lv neg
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
  obtain ⟨t',l',cash,move⟩ := refill (B:=B) k (tail.future (ct p)) cap
  obtain ⟨y',lt,notin,paid⟩ := answer (Q:=Q) (i:=i) (j:=j) (D:=pred) (B:=B)
    ⟨l',c.len,move _ _ core.num (show 1 < 14 by decide),move _ _ core.bad (show 11 < 14 by decide)⟩
    (move _ _ fail (show 10 < 14 by decide)) cash
  exact wrong ⟨j,y',mj,lt,fun h => notin ⟨h,lt⟩,paid⟩

variable {d α : O}

theorem Charge.above (a : Charge o n Q i) (l : rank Q i ≤ rank P j) : Charge o n P j := by
  obtain ⟨s,cl,h,rfl⟩ := R5KFairSpan.point l
  obtain ⟨B,ρ,w,c,p⟩ := a
  exact ⟨B,_,_,Map.core s cl B h c p⟩

theorem Charge.lower (a : Charge o n Q i) (l : j ≤ n) : Charge o j Q i := by
  obtain ⟨B,ρ,w,c,p⟩ := a
  exact ⟨B,ρ,w,c,p.lower l⟩

theorem forcePoint (cap : 14 ≤ n) (no : ¬Charge o n P j) (le : α ≤ rank P j) :
    Force (J (n+2)) (Order.succ α) := by
  refine ⟨rung (by omega),?_⟩
  intro B o' ρ Q S d earn i bad
  letI := Q.full.wo
  have lo := earn i (reset bad (rung (n:=n+1) (by omega)) (prices (by omega)) 0)
  by_contra! lt
  have small : rank Q i - d ≤ α := by
    apply Order.lt_succ_iff.mp
    apply (isNormal_add_right d).strictMono.lt_iff_lt.mp
    rwa [Ordinal.add_sub_cancel_of_le lo]
  obtain ⟨s,mi,a,dom⟩ := R5KFairSpan.segment i lo (small.trans le)
  have fail : ¬Charge o' n P (s.map i) := fun c => no (c.above a)
  have two := reset bad (rung (n:=n+1) (by omega)) (prices (by omega)) 2
  obtain ⟨z,y,mz,l,nm,t⟩ := slice s mi cap fail two
  exact nm ((dom y).mpr ⟨earn _ t,((typein_lt_typein Q.full.lt).mpr l).le.trans
    ((dom z).mp mz).2⟩)

#print axioms forcePoint
end R5KFairCheckpoint
