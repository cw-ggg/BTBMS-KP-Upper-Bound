import R5NewAlignedStep

/-! 沿内部原始码归纳，同步读取改名矩阵的小表真值与全表真值。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof.Low.Small.Alignment
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation R5TranslateVerified
variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}
    {D : Basis M} [OrderedBasis D] {W : Scope D} {A : Frame W}
    {B F : Bool → Obj D} {V : Obj D → Obj D → Obj D → Prop} {t : Obj D}
    {T : Tags R A B V t} {g y z : Obj D}
open R5TranslateLow
variable {L : Obj D → Obj D → Prop} {S : Table T} {b k e n l : M.N} {s : Bool}

theorem step (P : Pool W B F)
    (E : Equations R (Pool.domain F) g (atoms R A B F V L) (Pool.change B F))
    (f : R5TranslateLow.Forest R l n) (ih : ∀ j, j < k → Good S F g s b n l j) :
    Good S F g s b n l k := by
  rintro i cur p rfl e ⟨h,c,t⟩ y m z o a
  have d := f _ h c.1 _ t.1 t.2
  obtain ⟨e₀,e₁,e₂,e₃,e₄,e₅,e₆⟩ := cur.step
  rcases cur.syn.root R with ⟨r,_⟩|⟨r,_⟩|⟨r,_⟩|⟨r,u,_⟩|⟨r,u,v,_⟩|⟨r,u,_⟩|⟨r,u,_⟩
  · rw [(e₀ r).2.2] at a d ⊢
    obtain ⟨⟨_,w⟩,q⟩ := d.1 (R.left_pair _ _)
    simp only [Eqn,R.left_pair,R.right_pair] at w q
    erw [q]
    exact eqn P E m o a w
  · by_cases x : R.left (R.right k) = R.zero
    · obtain ⟨j,l,t⟩ := (e₁ r).1 x
      rw [t] at d a ⊢
      have q := d.2.1 (R.left_pair _ _)
      simp only [R5TranslateVerified.Rel,R.left_pair,R.right_pair] at q
      erw [q.2.1 trivial]
      exact rel P E m o a q.1.2 (k:=1) (k':=2) (by decide) (by decide) (family_skip j l) _
    rw [((e₁ r).2 x).2.2] at d a ⊢
    have q := d.2.1 (R.left_pair _ _)
    simp only [R5TranslateVerified.Rel,R.left_pair,R.right_pair] at q
    erw [q.2.2 x]
    exact rel P E m o a q.1.2 (k:=0) (k':=0) (by decide) (by decide) (by simp) _
  · rw [(e₂ r).2] at d a ⊢
    have q := d.2.2.1 (R.left_pair _ _)
    simp only [R.left_pair,R.right_pair] at q
    erw [q.2]
    exact rel P E m o a q.1.2 (k:=0) (k':=1) (by decide) (by decide) (by simp) _
  · rw [e₃ r] at c d h a ⊢
    have q := d.2.2.2.1 (R.left_pair _ _)
    simp only [neg,R.right_pair] at q
    have w := neg_child R c
    erw [q.2.2.2,S.neg _ o,E.negation _ _ m]
    exact not_congr (ih _ u.1 i (cur.down u).1 _ rfl e
      ⟨w.1.trans h,c.child R w,q.1⟩ y m z o (restrict a q.2.1.symm.le q.2.2.1.symm.le))
  · rw [e₄ r] at c d h a ⊢
    have q := d.2.2.2.2.1 (R.left_pair _ _)
    simp only [Con,R.left_pair,R.right_pair] at q
    obtain ⟨w,j⟩ := and_child R c
    erw [q.2.2.2.2,S.conj _ o,sat_con E m]
    exact and_congr (ih _ u.1 i (cur.down u).1 _ rfl e ⟨w.1.trans h,c.child R w,q.1⟩ y m z o
      (restrict a (Dest.left_le q.2.2.1) (Dest.left_le q.2.2.2.1)))
      (ih _ v.1 i (cur.down v).1 _ rfl e ⟨j.1.trans h,c.child R j,q.2.1⟩ y m z o
      (restrict a (Dest.right_le q.2.2.1) (Dest.right_le q.2.2.2.1)))
  · rw [e₅ r] at c d h a ⊢
    have q := d.2.2.2.2.2.1 (R.left_pair _ _)
    have w := (children R c).2.2 (.inl (R.left_pair _ _))
    simp only [ex,R.right_pair] at q w
    exact quant P E m o a (by decide) q (ih _ u.1 _ (cur.down u).2 _ rfl _
      ⟨w.1.trans h,c.child R w,q.2.2.2.1⟩)
  rw [e₆ r] at c d h a ⊢
  have q := d.2.2.2.2.2.2 (R.left_pair _ _)
  have w := (children R c).2.2 (.inr (R.left_pair _ _))
  simp only [ex,R.left_pair,R.right_pair] at q w
  have t := q.1 trivial
  exact quant P E m o a (by decide) t (ih _ u.1 _ (cur.down u).1 _ rfl _
    ⟨w.1.trans h,c.child R w,t.2.2.2.1⟩)

end R5NewClock.Proof.Low.Small.Alignment

namespace R5NewClock.Proof.Low.Small
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation R5TranslateVerified
open R5TranslateLow
variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}
    {D : Basis M} [OrderedBasis D] {W : Scope D} {A : Frame W}
    {B F : Bool → Obj D} {V : Obj D → Obj D → Obj D → Prop} {t : Obj D}
    {T : Tags R A B V t} {g : Obj D} {L : Obj D → Obj D → Prop} {b e : M.N}

theorem aligned (P : Pool W B F) (wg : W.has g)
    (E : Equations R (Pool.domain F) g (atoms R A B F V L) (Pool.change B F))
    (S : Table T) {s : Bool} (r : Trace R s b)
    (c : Call R e (moved R s R.zero b))
    {y z : Obj D} (m : mem y (Pool.domain F)) (n : mem z S.a)
    (a : Agree S F s e (moved R s R.zero b) y z) :
    Sat D S.g (code R e (moved R s R.zero b)) z ↔ Sat D g (code R e (moved R s R.zero b)) y := by
  obtain ⟨u,l,h,t,f⟩ := c.closed
  have j := (well_mem P.nums.omega).induct P.nums.omega (Alignment.good_slice P wg S s b u l)
  have d := j (by
    intro x hx ih
    obtain ⟨k,rfl⟩ := (numbers _).mp hx
    refine ⟨k,rfl,Alignment.step P E f ?_⟩
    intro i hi
    have v := (nat_lt D i k).mpr (by rw [R.less]; exact hi)
    obtain ⟨_,p,q⟩ := ih _ (nat_mem D i) v
    obtain rfl := nat_inj D p
    exact q) _ (nat_mem D b)
  obtain ⟨_,p,q⟩ := d
  obtain rfl := nat_inj D p
  exact q _ r.root _ rfl e ⟨h,c.syn,t⟩ y m z n a

end R5NewClock.Proof.Low.Small
