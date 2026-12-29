import R5KFairCompileStack

/-! Seven charges to find a smaller positive member. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairCompile
open R5KLowerGap R5KLowerRestart.FairRun R5KWorlds Tag OmegaY.PTO.Gap
open NumF (noneLeast least excludes)

variable {w v : World} {f : X → X} {s : List ℕ} {B : Body} {o : OrderD} {ρ : Valuation}
  {Q : Declared.Order} {j : ℕ} {a b : NumF} {i : Bool}

abbrev At (B : Body) (o : OrderD) (ρ : Valuation) (w : World) (i : Bool) (a : NumF) :=
  H B o ρ w (num i a)
abbrev PaidStep (o : OrderD) (ρ : Valuation) (w v : World) (f : X → X) := Step o ρ w v 5 0 f

theorem keepNum (h : PaidStep o ρ w v f) (x : At B o ρ w i a) (d : a.depth ≤ 5) :
    At B o ρ v i a := H.carry x h.toKeep (cheap d _)

theorem decidePaid (B : Body) (l : Lose o ρ w) (pay : Cash w (14::s)) (d : a.depth ≤ 5) :
    ∃ v f, PaidStep o ρ w v f ∧ Cash v s ∧ (At B o ρ v false a ∨ At B o ρ v true a) := by
  obtain ⟨v,f,h,k,e|e⟩ := spend (t := num false a) (B := B) l pay (show 13 < 14 by decide)
    (cheap (L := 5) (t := num false a) d 0)
  · exact ⟨v,f,h,k,.inl e⟩
  exact ⟨v,f,h,k,.inr (not_not.mp e)⟩

theorem failPaid (l : Lose o ρ w) (pay : Cash w (14::s)) (d : a.depth ≤ 5)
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

def Bad (B : Body) (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (j : ℕ) (s : List ℕ) :=
  ∃ w, Core B o ρ Q j 5 w ∧ Cash w s

theorem descend (a : Bad B o ρ Q j (List.replicate 7 14 ++ s)) :
    ∃ y, Q.full.lt y j ∧ Bad B o ρ Q y s := by
  obtain ⟨w,c,k⟩ := a
  change Cash w (14::14::14::14::14::14::14::s) at k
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
end R5KFairCompile
