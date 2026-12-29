import R5NewRenameSlice

/-! 量词两边同步写入相同值。Cross 的第二支保证其余自由变元躲开两处绑定。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof.Renaming
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation R5TranslateLogic Pool
variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}
    {D : Basis M} [OrderedBasis D] {W : Scope D} {A : Frame W}
    {B F : Bool → Obj D} {g z w z' w' : Obj D}
    {V : Obj D → Obj D → Obj D → Prop} {L : Obj D → Obj D → Prop}
    {b : Bool} {e p u k x y i j l n : M.N}

omit [LinearOrder M.N] [Zero M.N] in
theorem same_value (P : Pool W B F) (m : mem z (domain F)) (n : mem w (domain F))
    {v : Obj D} (a : look F b z (natObj D i) v) (c : look F b w (natObj D j) v) :
    Same B F z w b i j := fun _ _ => ⟨fun h => P.unique m a h ▸ c, fun h => P.unique n c h ▸ a⟩

omit [LinearOrder M.N] [Zero M.N] in
theorem patch_same {s : Bool} (t : updates (change B F) b x z z') (h : ¬(b=s ∧ x=i)) :
    Same B F z z' s i i :=
  t _ _ (nat_mem D i) (fun ⟨a,c⟩ => h ⟨a,nat_inj D c⟩)

theorem crossing (a : Agree R B F e p z w) (f : Carry R (!b) e p u k)
    (r : Cross R b e p u k x y) (s : updates (change B F) b x z z')
    (t : updates (change B F) b y w w') (h : Same B F z' w' b x y) : Agree R B F u k z' w' := by
  rintro c i _ ⟨m,v,rfl⟩
  have old (d : Use R c e p i (lookup R c u i)) (l : ¬(b=c ∧ x=i))
      (j : ¬(b=c ∧ y=lookup R c u i)) : Same B F z' w' c i (lookup R c u i) := by
    intro q g
    exact (patch_same s l q g).symm.trans ((a _ _ _ d q g).trans (patch_same t j q g))
  by_cases q : b=c
  · subst c
    rcases r i m v with ⟨d,h'⟩|⟨d,h',o⟩
    · rw [h',d]; exact h
    exact old o (fun l => d l.2.symm) (fun l => h' l.2.symm)
  have j : c = !b := by cases b <;> cases c <;> simp_all
  apply old _ (fun l => q l.1) (fun l => q l.1)
  rw [j] at v ⊢; exact f i m v

theorem quant (P : Pool W B F) (d : Equations R (domain F) g (atoms R A B F V L) (change B F))
    (m : mem z (domain F)) (o : mem w (domain F)) (a : Agree R B F e p z w)
    (f : Carry R (!b) e p u k) (r : Cross R b e p u k x y)
    (ih : ∀ z, mem z (domain F) → ∀ w, mem w (domain F) →
      Agree R B F u k z w → (Sat D g k z ↔ Sat D g (target R u) w)) :
    Sat D g (ex R (tag b) x k) z ↔ Sat D g (ex R (tag b) y (target R u)) w := by
  rw [d.quantifier _ _ _ _ m,d.quantifier _ _ _ _ o]
  constructor
  · rintro ⟨z',j,s,h⟩
    obtain ⟨_,c,v⟩ := P.total j b (nat_mem D x)
    obtain ⟨w',i,t,v'⟩ := P.write o (nat_mem D y) c
    exact ⟨_,i,t,(ih _ j _ i (crossing a f r s t (same_value P j i v v'))).mp h⟩
  rintro ⟨w',i,t,h⟩
  obtain ⟨_,c,v'⟩ := P.total i b (nat_mem D y)
  obtain ⟨z',j,s,v⟩ := P.write m (nat_mem D x) c
  exact ⟨_,j,s,(ih _ j _ i (crossing a f r s t (same_value P j i v v'))).mpr h⟩

omit [LinearOrder M.N] [Zero M.N] in
theorem same_apply {Q : Obj D → Obj D → Prop}
    (a : Same B F z w false x i) (c : Same B F z w b y j) :
    applyAt B F b z (natObj D x) (natObj D y) Q ↔ applyAt B F b w (natObj D i) (natObj D j) Q :=
  exists_congr fun _ => and_congr_right fun m => and_congr (a _ m)
    (exists_congr fun _ => and_congr_right fun n => and_congr (c _ n) Iff.rfl)

theorem children (c : Inspect R x p) :
    (R.left p = num R 3 → Child R p (R.right p)) ∧
    (R.left p = num R 4 → Child R p (R.left (R.right p)) ∧ Child R p (R.right (R.right p))) ∧
    (R.left p = num R 5 ∨ R.left p = num R 6 → Child R p (R.right (R.right p))) := by
  have eq (i j : ℕ) : num R i = num R j ↔ i=j := (numeral_inj R).eq_iff
  rcases c with ⟨t,_⟩|⟨t,_⟩|⟨t,_⟩|⟨t,c,_⟩|⟨t,c,b,_⟩|⟨t,c,_⟩|⟨t,c,_⟩ <;>
    simp [t,eq] <;> first | assumption | exact ⟨c,b⟩

theorem two (p : M.N) {j : ℕ} (h : R.left p = num R j) : p = R.pair (num R j)
    (R.pair (R.left (R.right p)) (R.right (R.right p))) := by
  rw [R.pair_unpair,← h,R.pair_unpair]

theorem three (p : M.N) (h : R.left p = num R 1) : p = relCode R (R.left (R.right p))
    (R.left (R.right (R.right p))) (R.right (R.right (R.right p))) := by
  rw [relCode,R.pair_unpair]; exact two _ h

theorem step (P : Pool W B F) (d : Equations R (domain F) g (atoms R A B F V L) (change B F))
    (forest : Forest R l n) (sx : ∀ p, p < n → IsCode R p → Inspect R x p)
    (ih : ∀ k, k < p → Good R B F g l n k) : Good R B F g l n p := by
  intro b c e h z m w o a
  have child := children (sx _ b c)
  have down (k q) (r : Child R p k) (v : Down R l e p k q) : Sat D g k z ↔ Sat D g q w := by
    obtain ⟨u,_,t,rfl,f,j⟩ := v
    refine ih k r.1 (r.1.trans b) r.2 u t _ m _ o ?_
    rintro s i _ ⟨r,l,rfl⟩
    apply a
    cases s; exact f i r l; exact j i r l
  obtain ⟨t,r⟩ := forest p b c e h.1 h
  have bind (s : Bool) (j : R.left p = num R (tag s)) (v : Bind R s l e p) :
      Sat D g p z ↔ Sat D g (target R e) w := by
    obtain ⟨u,_,live,k,f,r⟩ := v
    have y := child.2.2 (by rw [j]; cases s; exact .inl rfl; exact .inr rfl)
    have q := quant P d m o a f r (ih _ y.1 (y.1.trans b) y.2 u live)
    rw [k] at q
    rw [two p j,two _ (t.symm.trans j)]
    exact q
  rcases r with ⟨j,i,k⟩|⟨j,x,i,k⟩|⟨j,i,k⟩|⟨j,v⟩|⟨j,v,v'⟩|⟨j,v⟩|⟨j,v⟩
  · rw [two _ j,two _ (t.symm.trans j),d.atomic _ (by decide) _ _ m,d.atomic _ (by decide) _ _ o,
      atom_eq R A,atom_eq R A]
    exact same_apply (a _ _ _ i) (a _ _ _ k)
  · rw [three _ j,three _ (t.symm.trans j),relCode,relCode,d.atomic _ (by decide) _ _ m,
      d.atomic _ (by decide) _ _ o,atom_rel R A,atom_rel R A,x]
    exact same_apply (a _ _ _ i) (a _ _ _ k)
  · rw [two _ j,two _ (t.symm.trans j),d.atomic _ (by decide) _ _ m,d.atomic _ (by decide) _ _ o,
      atom_mem R A,atom_mem R A]
    exact same_apply (a _ _ _ i) (a _ _ _ k)
  · have one (k : M.N) (y : R.left k = num R 3) : k = neg R (R.right k) := by
      rw [neg,← y,R.pair_unpair]
    rw [one _ j,one _ (t.symm.trans j),d.negation _ _ m,d.negation _ _ o]
    exact not_congr (down _ _ (child.1 j) v)
  · rw [two _ j,two _ (t.symm.trans j),d.conjunction _ _ _ m,d.conjunction _ _ _ o]
    exact and_congr (down _ _ (child.2.1 j).1 v) (down _ _ (child.2.1 j).2 v')
  · exact bind false j v
  exact bind true j v

end R5NewClock.Proof.Renaming
