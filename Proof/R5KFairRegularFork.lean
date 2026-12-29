import R5KFairRegularPaid
/-! Two distinct legal steps with the same paid target. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairRegular
open R5KFairCompile hiding member
open Function R5KLogic R5KLowerGap R5KFairFamilies
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KLowerRestart.FairRun (X graph)

variable {w v : World} {o : OrderD} {ρ : Valuation} {k L : ℕ} {f g : X → X}
  {x : Obj} {R : Obj → Obj → Prop}

def Local (v : World) (R : Obj → Obj → Prop) (a b : Obj) := Avail v a ∧ R a b

def Twin (w v : World) (R : Obj → Obj → Prop) (f g : X → X) :=
  ∀ t, Avail w t → shift f t ≠ shift g t →
    ∀ z, Avail v z → (R z (shift f t) ↔ ¬R z (shift g t)) →
    ∃ u, Avail w u ∧ R (shift f u) (shift f t) ∧ R (shift g u) (shift g t) ∧
      (shift f u = z ∨ shift g u = z)

theorem twin_obstacle (a : Avail w x) (ne : shift f x ≠ shift g x)
    (wf : Acc (Local v R) (shift f x)) (m : ∀ u, Avail w u → Avail v (shift f u))
    (twin : Twin w v R f g) :
    ∃ t, Avail w t ∧ shift f t ≠ shift g t ∧
      ∀ z, Avail v z → (R z (shift f t) ↔ R z (shift g t)) := by
  generalize e : shift f x = y at wf
  induction wf generalizing x with
  | intro y _ ih =>
    subst y
    by_cases s : ∀ z, Avail v z → (R z (shift f x) ↔ R z (shift g x))
    · exact ⟨x,a,ne,s⟩
    push Not at s
    obtain ⟨z,k,b⟩ := s
    have d : R z (shift f x) ↔ ¬R z (shift g x) := by tauto
    obtain ⟨u,j,r,l,h⟩ := twin x a ne z k d
    apply ih _ ⟨m u j,r⟩ j _ rfl
    intro eq
    rcases h with e|e
    · rw [← e,eq] at d; exact (d.mp (eq ▸ r)) l
    rw [← e,← eq] at d; exact (d.mp r) (eq.symm ▸ l)

def Image (w v : World) (P R : Obj → Obj → Prop) (f : X → X) :=
  ∀ t, Avail w t → ∀ z, Avail v z → (R z (shift f t) ↔ ∃ u, Avail w u ∧ P u t ∧ shift f u = z)

theorem image_twin {P : Obj → Obj → Prop} (a : Image w v P R f) (b : Image w v P R g)
    (j : ∀ u, Avail w u → Avail v (shift f u)) (l : ∀ u, Avail w u → Avail v (shift g u)) :
    Twin w v R f g := by
  intro t k _ z e h
  by_cases r : R z (shift f t)
  · obtain ⟨u,s,p,m⟩ := (a t k z e).mp r
    exact ⟨u,s,m.symm ▸ r,(b t k _ (l u s)).mpr ⟨_,s,p,rfl⟩,.inl m⟩
  have d := not_not.mp (mt h.mpr r)
  obtain ⟨u,s,p,m⟩ := (b t k z e).mp d
  exact ⟨u,s,(a t k _ (j u s)).mpr ⟨_,s,p,rfl⟩,m.symm ▸ d,.inr m⟩

theorem fork (o : OrderD) (L k : ℕ) :
    ∃ ρ w v f g x, Lose o ρ w ∧ Pay w (bank L (k+1)) ∧ Step o ρ w v L k f ∧
      Step o ρ w v L k g ∧ v.d < w.d ∧ v.A = w.A ∧ Avail w x ∧ shift f x ≠ shift g x := by
  obtain ⟨p,d,l,_,edge⟩ := graph.pair (bank L (k+1))
  let w : World := ⟨d,{p.val},by simpa using (show p.val < d.val from l),{0},bank L (k+1)⟩
  let ρ : Valuation := fun _ => Order.succ (Inc o d)
  have loss : Lose o ρ w := fun _ _ => Order.lt_succ _
  have m : p.val ∈ w.S := Finset.mem_singleton_self _
  have pay : Pay w (bank L (k+1)) := ⟨_,m,edge⟩
  obtain ⟨v,f,x,h,r,_⟩ := freshAt (w := w) m edge (show bank L k < bank L (k+1) from Nat.lt_succ_self _)
  let g : X → X := fun _ => x
  have same {z : X} (b : z ∈ w.S) : z = p.val := Finset.mem_singleton.mp b
  have t : Keep w v (bank L (k+1)) g := by
    refine ⟨⟨fun _ => h.memx,?_,?_,h.nums,h.reg,?_⟩,?_⟩
    · intro a b i j lt; exact (lt.ne ((same i.1).trans (same j.1).symm)).elim
    · intro a i; rw [same i.1]; exact (v.below _ h.memx).le.trans r.short
    · intro a b i j n _ e
      have q : a = b := (same j.1).trans (same n.1).symm
      exact ((R5KLowerRestart.Route.Edge.lt e).ne q).elim
    intro _ _ _ _ lt _
    exact lower h.edge (Nat.le_of_lt_succ lt)
  have z := loss.down h.lt.le h.same
  refine ⟨ρ,w,v,f,g,(0,[p.val]),loss,pay,⟨h.toKeep,z,h.paid⟩,⟨t,z,h.paid⟩,
    h.lt,h.same,by simpa [Avail] using m,?_⟩
  exact fun j => (h.late m).ne (List.singleton_inj.mp (congrArg Prod.snd j))


/-- Even a world-dependent choice of columns cannot satisfy these three
requirements at every legal paid step, for any one fixed L and k. -/
theorem fork_obstacle (o : OrderD) (L k : ℕ) :
    ∃ ρ w v f g x, Lose o ρ w ∧ Pay w (bank L (k+1)) ∧ Step o ρ w v L k f ∧
      Step o ρ w v L k g ∧ v.d < w.d ∧ Avail w x ∧ shift f x ≠ shift g x ∧
      ∀ P R : Obj → Obj → Prop, Image w v P R f → Image w v P R g →
        Acc (Local v R) (shift f x) →
        ∃ a b, Avail v a ∧ Avail v b ∧ a ≠ b ∧ ∀ z, Avail v z → (R z a ↔ R z b) := by
  obtain ⟨ρ,w,v,f,g,x,l,p,h,j,d,_,a,n⟩ := fork o L k
  refine ⟨ρ,w,v,f,g,x,l,p,h,j,d,a,n,fun _ _ r s t => ?_⟩
  have u := fun u (e : Avail w u) => available h.toKeep e
  have y := fun u (e : Avail w u) => available j.toKeep e
  obtain ⟨b,e,z,k⟩ := twin_obstacle a n t u (image_twin r s u y)
  exact ⟨_,_,u b e,y b e,z,k⟩

end R5KFairRegular
