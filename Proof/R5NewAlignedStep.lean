import R5NewAlignedSlice
import R5NewModesDest

/-! 两张表按低型绑定同步写入。钟模式跳过的族号在数与实数绑定下不变。 -/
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
    {T : Tags R A B V t} {g y z : Obj D} {s : Bool} {X : Type} {τ : Input D X}
open R5TranslateLow
variable {L : Obj D → Obj D → Prop} {S : Table T} {p q e i j n l : M.N} {k : ℕ}

theorem restrict (a : Agree S F s e p y z) (d : dep R q ≤ dep R p) (w : width R q ≤ width R p) :
    Agree S F s e q y z := by
  have u : R.S (dep R q) ≤ R.S (dep R p) := by
    rw [R.s]; exact (R.M.next _ _).mpr (R.M.lt_next_iff.mpr d)
  intro k h i t b
  obtain ⟨r,v⟩ := a _ h _ (t.trans_le w) b
  exact ⟨u.trans_lt r,v⟩

theorem advance (P : Pool W B F) (a : Agree S F s e p y z) (h : k≤1)
    (d : Quant R k n l e p q) {v y' z' : Obj D}
    (u : Write B F y (fresh R q) v y') (w : S.write z (fresh R q) v z') :
    Agree S F s (bind R k e (fresh R q)) q y' z' := by
  have lt : R.S (dep R q) < fresh R q := by unfold fresh; rw [R.s]; exact R.M.lt_next _
  obtain ⟨_,m,o⟩ := S.keep w
  intro j hj i hi b
  rcases classify d.2.2.1.2 hj hi with ⟨_,_,r⟩|⟨x,hx,t,r⟩
  · erw [r]
    refine ⟨lt,?_⟩
    intro c _ f
    exact P.unique u.1 u.2.2 f ▸ m
  have ok : ¬(s = true ∧ j = 2 ∧ x = R.S R.zero) := by
    rintro ⟨hs,hj',hx'⟩
    rw [if_neg (show j ≠ k by omega)] at t
    exact b ⟨hs,hj',t.trans hx'⟩
  obtain ⟨f,g⟩ := a j hj x (hx.trans_le d.2.1.symm.le) ok
  rw [d.1] at f
  erw [r]
  refine ⟨lt.trans f,?_⟩
  intro c hc r'
  exact o _ f.ne _ hc (g _ hc ((u.2.1 false _ (nat_mem D _) (fun t => f.ne (nat_inj D t.2)) _ hc).mpr r'))

variable (P : Pool W B F) (E : Equations R (Pool.domain F) g (atoms R A B F V L) (Pool.change B F))
include P E

theorem quant (m : mem y (Pool.domain F)) (o : mem z S.a) (a : Agree S F s e p y z)
    (h : k≤1) (d : Quant R k n l e p q)
    (ih : let e' := bind R k e (fresh R q)
          ∀ y', mem y' (Pool.domain F) → ∀ z', mem z' S.a → Agree S F s e' q y' z' →
          (Sat D S.g (code R e' q) z' ↔ Sat D g (code R e' q) y')) :
    Sat D S.g (code R e p) z ↔ Sat D g (code R e p) y := by
  let x := fresh R q
  let b := code R (bind R k e x) q
  have sync {U : Type} (f : U → Obj D) (hf : ∀ u, mem (f u) (B false))
      (w : ∀ u, ∃ z', S.write z x (f u) z') :
      (∀ u z', S.write z x (f u) z' → Sat D S.g b z') ↔
      (∀ u y', Write B F y x (f u) y' → Sat D g b y') := by
    constructor
    · intro r u y' v
      obtain ⟨z',w'⟩ := w u
      exact (ih _ v.1 _ (S.keep w').1 (advance P a h d v w')).mp (r u z' w')
    intro r u z' w'
    obtain ⟨y',v⟩ := P.write m (nat_mem D x) (hf u)
    exact (ih _ v.1 _ (S.keep w').1 (advance P a h d v w')).mpr (r u y' v)
  rw [d.2.2.2.2]
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · rw [S.num _ o,sat_num P E T m]
    exact sync T.N T.num_in (S.number _ o x)
  rw [S.set _ o,sat_real P E T m]
  exact sync T.X T.real (S.real _ o x)

omit E in
theorem lookup (m : mem y (Pool.domain F)) (a : Agree S F s e p y z) (hk : k≤2)
    (h : R.S i ≤ width R p) (b : ¬ (s = true ∧ k = 2 ∧ i = R.S R.zero)) :
    let x := natObj D (dest R k e i)
    ∃ v, mem v (B false) ∧ Pool.look F false y x v ∧ S.look z x v := by
  obtain ⟨v,hv,r⟩ := P.total m false (nat_mem D (dest R k e i))
  have hi : i < R.S i := by rw [R.s]; exact R.M.lt_next _
  exact ⟨v,hv,r,(a k hk i (hi.trans_le h) b).2 v hv r⟩

theorem eqn (m : mem y (Pool.domain F)) (o : mem z S.a) (a : Agree S F s e p y z)
    (w : MaxEq (R.S i) (R.S j) (width R p)) :
    let q := Eqn R (dest R 0 e i) (dest R 0 e j)
    Sat D S.g q z ↔ Sat D g q y := by
  obtain ⟨u,hu,c,d⟩ := lookup P m a (k:=0) (by decide) (Dest.left_le w) (by simp)
  obtain ⟨v,hv,t,r⟩ := lookup P m a (k:=0) (by decide) (Dest.right_le w) (by simp)
  exact (S.eq _ o _ _ _ _ hu hv d r).trans (((E.atomic 0 (by decide) _ _ m).trans
    ((atom_eq R A _ _).trans (apply_iff P m hu hv c t))).symm)

theorem rel {k' : ℕ} (m : mem y (Pool.domain F)) (o : mem z S.a) (a : Agree S F s e p y z)
    (w : MaxEq (R.S i) (R.S j) (width R p)) (h : k≤1) (h' : k'≤2)
    (b : ¬ (s = true ∧ k' = 2 ∧ j = R.S R.zero)) (r : M.N) :
    let q := Rel R r (dest R k e i) (dest R k' e j)
    Sat D S.g q z ↔ Sat D g q y := by
  obtain ⟨u,hu,c,d⟩ := lookup P m a (k:=k) (by omega) (Dest.left_le w) (fun j => by have := j.2.1; omega)
  obtain ⟨v,hv,t,l⟩ := lookup P m a h' (Dest.right_le w) b
  exact (S.rel _ o _ _ _ _ _ hu hv d l).trans (sat_rel P E r m hu hv c t).symm

omit P E in
theorem family_skip {x : M.N}
    (h : x = R.zero → familyAt R s x = R.zero)
    (u : x ≠ R.zero → familyAt R s x = if s then R.S (R.S (R.S x)) else x) :
    ¬ (s = true ∧ 2 = (2 : ℕ) ∧ familyAt R s x = R.S R.zero) := by
  rintro ⟨rfl,_,e⟩
  have lt (a : M.N) : a < R.S a := by rw [R.s]; exact R.M.lt_next _
  by_cases b : x = R.zero
  · exact (lt R.zero).ne ((h b).symm.trans e)
  rw [u b,if_pos rfl] at e
  have d : R.S R.zero ≤ R.S x := by
    rw [R.s,R.z]; exact (R.M.next _ _).mpr (R.M.lt_next_iff.mpr (R.M.zero _))
  exact (d.trans_lt ((lt _).trans (lt _))).ne' e

end R5NewClock.Proof.Low.Small.Alignment
