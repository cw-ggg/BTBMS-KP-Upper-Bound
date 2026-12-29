import R5KVarySeedGame

/-! The stack registers dynamic price templates with separate witnesses. Its last seven payment
steps are still exactly J 14. Adapted from FairCompile.Stack and Descent. -/
set_option autoImplicit false
noncomputable section
namespace R5KVarySeed.Game
open R5KLowerGap R5KWorlds BTBMS OmegaY.PTO.Gap
open R5KLowerRestart.FairRun (graph X)
open R5KFairCompile (D OrderD Inc bank Tag move positive depth fee
  fee_move move_comp cheap child)
open R5KFairCompile.Tag
open NumF (noneLeast least excludes)

noncomputable def Stack (w : World) : X → List Key → Prop
  | _, [] => True
  | y, q :: s => ∃ x, Pre w y x ∧ q ∈ w.L ∧ Paid q x y ∧ Stack w x s
abbrev Cash (w : World) := Stack w w.d.val

variable {w v : World} {x y c : X} {f : X → X} {s : List Key} {q r : ℕ}
  {B : Body} {o : OrderD} {ρ : Valuation} {t : Tag}

theorem Stack.map (p : Place w v y f) (j : Pre w y x) (a : Stack w x s) : Stack v (f x) s := by
  induction s generalizing x with
  | nil => trivial
  | cons q s ih =>
    obtain ⟨z,m,l,e,h⟩ := a
    exact ⟨_,subplace p j m,p.reg l,p.inside (earlier j m) j l e,ih (earlier j m) h⟩

theorem Stack.future (a : Stack w c s) (h : Future w v c f) : Cash v s := by
  cases s with
  | nil => trivial
  | cons q s =>
    obtain ⟨z,m,l,e,k⟩ := a
    exact ⟨_,whole (h.mem m),h.reg l,h.terminal m l e,k.map h.toPlace m⟩

theorem replicate {q r : Key} (e : Paid q w.d.val y) (l : w.d.val < y) (small : r < q) (leg : Legal r) (reg : r ∈ w.L)
    (a : Cash w s) (n : ℕ) : ∃ v, Keep w v 14 id ∧ v.d = w.d ∧ v.A = w.A ∧
      Cash v (List.replicate n r ++ s) := by
  induction n with
  | zero =>
    exact ⟨w,⟨⟨fun h => h.1,fun _ _ h => h,fun _ => le_rfl,Finset.Subset.refl _,Finset.Subset.refl _,
      fun _ _ _ e => e⟩,fun _ _ _ e => e⟩,rfl,rfl,a⟩
  | succ n ih =>
    obtain ⟨u,k,d,b,t⟩ := ih
    obtain ⟨z,j,ed,late,copy⟩ := place e l small leg
      u.S (by rw [← d]; exact u.below) u.L
    let v : World := ⟨w.d,insert z u.S,by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl|h; exact j; exact (late _ h).trans j,u.A,u.L⟩
    have ins : u.S ⊆ v.S := fun _ h => Finset.mem_insert_of_mem h
    have p : Place u v u.d.val id := ⟨fun h => ins h.1,fun _ _ h => h,fun _ => le_rfl,
      Finset.Subset.refl _,Finset.Subset.refl _,fun _ _ _ e => e⟩
    have g : Keep w v 14 id :=
      ⟨⟨fun h => ins (k.mem h),k.mono,k.left,k.nums,k.reg,k.inside⟩,fun _ _ _ e => e⟩
    refine ⟨v,g,rfl,b,?_⟩
    rw [List.replicate_succ,List.cons_append]
    refine ⟨z,⟨Finset.mem_insert_self ..,j⟩,g.reg reg,ed,?_⟩
    generalize List.replicate n r ++ s = rest at t ⊢
    cases rest with
    | nil => trivial
    | cons i rest =>
      obtain ⟨x,hx,low,edge,tail⟩ := t
      rw [d] at edge
      exact ⟨x,⟨ins hx.1,late _ hx.1⟩,low,copy _ hx.1 _ low edge,tail.map p hx⟩

theorem spend (l : Lose o ρ w) (pay : Cash w (J q::s)) (lt : r < q) (low : fee t < r) :
    ∃ v f, Down o ρ w v q r f ∧ Cash v s ∧
      (H B o ρ v (move f t) ∨ ¬duty B v (H B o ρ v) (move f t)) := by
  obtain ⟨c,m,_,e,tail⟩ := pay
  obtain ⟨v,f,x,a,h,follow⟩ := freshAt m.1 e lt
  by_cases d : ∀ u g, Future v u x g → Lose o ρ u → duty B u (H B o ρ u) (move g (move f t))
  · refine ⟨v,f,⟨a.toKeep,l.down a.lt.le a.same,a.paid⟩,tail.future h,.inl ?_⟩
    rw [holds,fee_move]
    exact ⟨x,a.memx,a.registered _ low.le,lower a.edge low.le,d⟩
  push Not at d
  obtain ⟨u,g,j,lv,bad⟩ := d
  obtain ⟨p,k⟩ := a.follow j
  rw [move_comp] at bad
  exact ⟨u,_,⟨p,lv,k⟩,tail.future (follow j),.inr bad⟩

abbrev Step (o : OrderD) (ρ : Valuation) (w v : World) (L k : ℕ) (f : X → X) :=
  Down o ρ w v (bank L (k+1)) (bank L k) f

structure Core (B : Body) (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (i L : ℕ)
    (w : World) : Prop where
  lose : Lose o ρ w
  len : 5 ≤ L
  num : H B o ρ w (.num true (.num i))
  bad : H B o ρ w (.num true (NumF.noneLeast Q))

variable {α : Type} {w v : World} {o : OrderD} {ρ : Valuation} {B : Body} {Q : Declared.Order}
  {i L k n : ℕ} {f : X → X}

theorem Core.move (z : Core B o ρ Q i L w) (h : Step o ρ w v L k f) : Core B o ρ Q i L v :=
  ⟨h.lose,z.len,z.num.carry h.toKeep (cheap (Nat.zero_le _) _),
    z.bad.carry h.toKeep (cheap z.len _)⟩

variable {w v : World} {f : X → X} {s : List Key} {B : Body} {o : OrderD} {ρ : Valuation}
  {Q : Declared.Order} {j : ℕ} {a b : NumF} {i : Bool}

abbrev At (B : Body) (o : OrderD) (ρ : Valuation) (w : World) (i : Bool) (a : NumF) :=
  H B o ρ w (num i a)
abbrev PaidStep (o : OrderD) (ρ : Valuation) (w v : World) (f : X → X) := Step o ρ w v 5 0 f

theorem keepNum (h : PaidStep o ρ w v f) (x : At B o ρ w i a) (d : a.depth ≤ 5) :
    At B o ρ v i a := H.carry x h.toKeep (cheap d _)

theorem decidePaid (B : Body) (l : Lose o ρ w) (pay : Cash w (J 14::s)) (d : a.depth ≤ 5) :
    ∃ v f, PaidStep o ρ w v f ∧ Cash v s ∧ (At B o ρ v false a ∨ At B o ρ v true a) := by
  obtain ⟨v,f,h,k,e|e⟩ := spend (t := num false a) (B := B) l pay (show 13 < 14 by decide)
    (cheap (L := 5) (t := num false a) d 0)
  · exact ⟨v,f,h,k,.inl e⟩
  exact ⟨v,f,h,k,.inr (not_not.mp e)⟩

theorem failPaid (l : Lose o ρ w) (pay : Cash w (J 14::s)) (d : a.depth ≤ 5)
    (n : At B o ρ w false a) :
    ∃ v f, PaidStep o ρ w v f ∧ Cash v s ∧ ¬duty B v (H B o ρ v) (num true a) := by
  obtain ⟨v,f,h,k,e|e⟩ := spend (t := num true a) (B := B) l pay (show 13 < 14 by decide)
    (cheap (L := 5) (t := num true a) d 0)
  · exact (conflict (t := num true a) h.lose e (keepNum h n d)).elim
  exact ⟨v,f,h,k,e⟩

theorem against (l : Lose o ρ w) (h : At B o ρ w true (.imp a b))
    (x : At B o ρ w true a) (y : At B o ρ w false b) : False := by
  obtain ⟨u,_,r,_,_,d⟩ := expose l h
  change At B o ρ u true a → ¬At B o ρ u false b at d
  exact d (H.carry x r (child (Nat.lt_succ_of_le (le_max_left ..))))
    (H.carry y r (child (Nat.lt_succ_of_le (le_max_right ..))))

def Bad (B : Body) (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (j : ℕ) (s : List Key) :=
  ∃ w, Core B o ρ Q j 5 w ∧ Cash w s

theorem descend (a : Bad B o ρ Q j (List.replicate 7 (J 14) ++ s)) :
    ∃ y, Q.full.lt y j ∧ Bad B o ρ Q y s := by
  obtain ⟨w,c,k⟩ := a
  change Cash w (J 14::J 14::J 14::J 14::J 14::J 14::J 14::s) at k
  obtain ⟨_,_,d,h,n|t⟩ := decidePaid B c.lose k (a := excludes Q j) (show 4 ≤ 5 by decide)
  · obtain ⟨v,_,r,_,_,ob⟩ := expose d.lose (c.move d).bad
    change ∀ i, ¬At B o ρ v false (excludes Q i) at ob
    exact (ob j (H.carry n r (child (show 4 < 5 by decide)))).elim
  have c1 := c.move d
  obtain ⟨_,_,d',h',n|u⟩ := decidePaid B c1.lose h (a := .imp (least Q j) (.test False))
    (show 3 ≤ 5 by decide)
  · exact (against d'.lose (keepNum d' t (show 4 ≤ 5 by decide)) (c1.move d').num n).elim
  have c2 := c1.move d'
  obtain ⟨_,_,r,k2,no|pos⟩ := decidePaid B c2.lose h' (a := .test False) (Nat.zero_le _)
  case inr => exact (truth r.lose pos).elim
  have c3 := c2.move r
  obtain ⟨_,_,g,k3,neg|yes⟩ := decidePaid B c3.lose k2 (a := least Q j) (show 2 ≤ 5 by decide)
  case inr =>
    exact (against g.lose (keepNum g (keepNum r u (show 3 ≤ 5 by decide)) (show 3 ≤ 5 by decide))
      yes (keepNum g no (Nat.zero_le _))).elim
  obtain ⟨v,_,d4,k4,p⟩ := failPaid (a := least Q j) g.lose k3 (show 2 ≤ 5 by decide) neg
  change ¬∀ y, ¬At B o ρ v false (.imp (.num y) (.test (¬Q.full.lt y j))) at p
  push Not at p
  obtain ⟨y,p⟩ := p
  obtain ⟨u',_,d5,k5,p'⟩ := failPaid (a := .imp (.num y) (.test (¬Q.full.lt y j))) d4.lose k4 (show 1 ≤ 5 by decide) p
  change ¬(At B o ρ u' true (.num y) → ¬At B o ρ u' false (.test (¬Q.full.lt y j))) at p'
  push Not at p'
  obtain ⟨v',_,d6,k6,pos⟩ := failPaid d5.lose k5 (Nat.zero_le _) p'.2
  have c6 := (((c3.move g).move d4).move d5).move d6
  exact ⟨y,not_not.mp pos,v',⟨c6.lose,c6.len,keepNum d6 p'.1 (Nat.zero_le _),c6.bad⟩,k6⟩

#print axioms descend
end R5KVarySeed.Game
