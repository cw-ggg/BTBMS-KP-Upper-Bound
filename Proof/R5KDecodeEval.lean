import R5KDecodeMove

/-! 同一键图的两种读取保持首差，并与模板求值交换。 -/
set_option autoImplicit false
namespace R5KDecode
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA Second Function BoundedDef GapStudy.Separation
open R5KReflector R5KVector OmegaY.PTO.Sentence.Local
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {k n : Num V} {E u a r s f g p : U}
  (R : RawModel (Eliminate.relation H)) (D : Stage V H.height k.val)

variable [LinearOrder (X V E)] {e : Num V ≃ X V E} (c : Chart H E e)
  (hi : Mem V u H.height) (h : Check.Succ V u E)

include c hi h in
omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem val_lt (x y : WithTop (X V E)) : x < y ↔ Mem V (val D x) (val D y) := by
  cases x using WithTop.recTopCoe with
  | top =>
    cases y using WithTop.recTopCoe with
    | top => exact iff_of_false (lt_irrefl _) (D.C.kp.no_self _)
    | coe y =>
      exact iff_of_false (not_lt_of_ge le_top) (fun q =>
        D.C.kp.no_self _ (D.label_ord.1 _ (label D hi h y) _ q))
  | coe x =>
    cases y using WithTop.recTopCoe with
    | top => exact iff_of_true (WithTop.coe_lt_top x) (label D hi h x)
    | coe y => exact WithTop.coe_lt_coe.trans (c.lt x y)

variable [Nonempty U]
include R c hi h in
theorem earlier_iff {P Q : Key k (X V E)} (b : Rep D E P r) (d : Rep D E Q s) :
    R5KVector.Earlier V D.alphabet k.val r s ↔ R5KReflector.Earlier P Q := by
  have v := (D.key _).mp b.1
  have w := (D.key _).mp d.1
  have inj : Function.Injective (val (E:=E) D) := by
    intro x y eq
    rcases lt_trichotomy x y with l|p|l
    · exact (D.C.kp.no_self _ (eq ▸ (val_lt D c hi h _ _).mp l)).elim
    · exact p
    exact (D.C.kp.no_self _ (eq ▸ (val_lt D c hi h _ _).mp l)).elim
  constructor
  · rintro ⟨j,l,z,x,_,p,y,_,q,m⟩
    obtain ⟨i,rfl⟩ := index R D.C.kp l
    rw [v.1.single p (b.2 i),w.1.single q (d.2 i)] at m
    refine ⟨i,(val_lt D c hi h _ _).mpr m,?_⟩
    intro j l
    exact inj (w.1.single ((z _ ((lt_iff R _ _).mp l) _ (in_alpha D hi h _)).mp
      (b.2 j)) (d.2 j))
  rintro ⟨i,l,z⟩
  refine ⟨_,idx R i,?_,_,in_alpha D hi h _,b.2 i,_,in_alpha D hi h _,d.2 i,
    (val_lt D c hi h _ _).mp l⟩
  intro j m x _
  obtain ⟨j',rfl⟩ := index R D.C.kp (D.len_ord.1 _ (idx R i) _ m)
  have t := b.2 j'
  rw [z _ ((lt_iff R _ _).mpr m)] at t
  exact ⟨fun u => v.1.single t u ▸ d.2 j',fun u => w.1.single (d.2 j') u ▸ t⟩

include R hi h in
omit [LinearOrder (X V E)] in
theorem eval_iff {t : Template k n} {F : I n → X V E} (b : Pattern (H:=H) t s)
    (d : Placed F f) (v : Mem V r D.keys) :
    R5KPoints.Eval V k.val n.val D.labels s f r ↔ Rep D E (eval t F) r := by
  constructor
  · intro p
    refine ⟨v,fun i => ?_⟩
    have q := b.2 i
    have z := p _ (idx R i)
    unfold R5KReflector.eval
    generalize t i = j at q ⊢
    cases j using WithTop.recTopCoe with
    | top => exact z.1 q
    | coe j => exact z.2 _ (idx R j) q _ (label D hi h (F j)) (d.2 j)
  intro p i l
  obtain ⟨i',rfl⟩ := index R D.C.kp l
  have z := p.2 i'
  have q := b.2 i'
  have w := b.1.1.1
  unfold R5KReflector.eval at z
  generalize t i' = j at q z
  cases j using WithTop.recTopCoe with
  | top =>
    refine ⟨fun _ => z,?_⟩
    intro j m u
    have eq : n.val = j := w.single q u
    exact (D.C.kp.no_self _ (eq.symm ▸ m)).elim
  | coe j =>
    constructor
    · intro u
      have eq : j.val.val = n.val := w.single q u
      exact (D.C.kp.no_self n.val (eq ▸ idx R j)).elim
    intro j' _ u x _ y
    have eq : j.val.val = j' := w.single q u
    subst j'
    rw [d.1.single y (d.2 j)]
    exact z

def target (F : I n → X V E) (a : X V E) (j : WithTop (I n)) : X V E :=
  WithTop.recTopCoe a F j

include R hi h in
omit [LinearOrder (X V E)] in
theorem atom_iff {t : Template k n} {F : I n → X V E} (b : Pattern (H:=H) t s)
    (d : Placed F f) (a : X V E) (g : U) (i : I n) (j : WithTop (I n)) :
    (∃ r, Mem V r D.keys ∧ R5KPoints.Atom D g n.val f a.val s i.val.val (ptr j).val r) ↔
      T D E g (eval t F) (F i) (target F a j) := by
  constructor
  · rintro ⟨r,v,z,x,_,m,y,_,q,w⟩
    have eq : y = (target F a j).val := by
      cases j using WithTop.recTopCoe with
      | top => exact q.elim (fun l => (D.C.kp.no_self _ l.1).elim) And.right
      | coe j =>
        rcases q with ⟨_,p⟩|⟨p,_⟩
        · exact d.1.single p (d.2 j)
        have eq : j.val.val = n.val := p
        exact (D.C.kp.no_self _ (eq ▸ idx R j)).elim
    rw [d.1.single m (d.2 i),eq] at w
    exact ⟨_,(eval_iff R D hi h b d v).mp z,w⟩
  rintro ⟨r,v,w⟩
  refine ⟨r,v.1,(eval_iff R D hi h b d v.1).mpr v,_,label D hi h _,d.2 i,
    _,label D hi h _,?_,w⟩
  cases j using WithTop.recTopCoe with
  | top => exact .inr ⟨rfl,rfl⟩
  | coe j => exact .inl ⟨idx R j,d.2 j⟩

end
end R5KDecode
