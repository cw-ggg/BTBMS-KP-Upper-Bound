import R5KDecodeGraph
import R5KLabelRead
import R5KReflectorCode

/-! 模板的顶标在对象侧为 n、在数码侧为 0。放置的两种表示读取相同的严格序。 -/
set_option autoImplicit false
namespace R5KDecode
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA Second Function BoundedDef GapStudy.Separation
open R5KReflector R5KVector OmegaY.PTO.Sentence.Local
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {k n : Num V} {E u a r s f g p : U}
  (R : RawModel (Eliminate.relation H)) (D : Stage V H.height k.val)

def ptr (j : WithTop (I n)) : Num V := WithTop.recTopCoe n (fun i => i.val) j

def Pattern (t : Template k n) (r : U) :=
  R5KPoints.Template V H.omega k.val n.val r ∧
    ∀ i : I k, Graph.Entry V r i.val.val (ptr (t i)).val

def Placed (F : I n → X V E) (f : U) := Graph.OnDomain V f n.val ∧
  ∀ i : I n, Graph.Entry V f i.val.val (F i).val

variable [Nonempty U]

theorem template_graph (M : KP V) {t : Template k n} (b : Coded R.M t) :
    ∃ r, Pattern (H:=H) t r := by
  obtain ⟨d,hd⟩ := b
  obtain ⟨B⟩ := digits R.toRaw
  obtain ⟨s,hs⟩ := successor R
  let P := fun i x => (B.At d.val i (0 : Num V).val ∧ x = n.val) ∨
    (Mem V x n.val ∧ ∃ z, Mem V z H.omega ∧ Graph.Entry V s x z ∧ B.At d.val i z)
  have test : Def V (up {id} id) (fun z : U × U => P z.1 z.2) := by
    unfold P Digits.At
    kp_form
  have spec (i : I k) (x : U) : P i.val.val x ↔ x = (ptr (t i)).val := by
    have eq (z : Num V) : B.At d.val i.val.val z.val ↔ z = addr R.M (t i) := by
      rw [B.at_iff,R.get,hd i]
    constructor
    · rintro (⟨b,rfl⟩|⟨l,z,w,y,b⟩)
      · have h := (eq 0).mp b
        generalize t i = v at h ⊢
        cases v using WithTop.recTopCoe with
        | top => rfl
        | coe j => exact (nz R.M j.val h.symm).elim
      obtain ⟨j,rfl⟩ := index R M l
      let a : Num V := ⟨z,(H.numbers _).mpr w⟩
      have h := ((hs j.val a).mp y).symm.trans ((eq a).mp b)
      generalize t i = v at h ⊢
      cases v using WithTop.recTopCoe with
      | top => exact (nz R.M _ h).elim
      | coe l => exact congrArg Subtype.val (inj R.M h)
    rintro rfl
    generalize t i = v at eq ⊢
    cases v using WithTop.recTopCoe with
    | top => exact .inl ⟨(eq _).mpr rfl,rfl⟩
    | coe j => exact .inr ⟨idx R j,_,num H (R.M.S j.val),(hs _ _).mpr rfl,(eq _).mpr rfl⟩
  obtain ⟨r,v,w⟩ := column R M (fun i => (ptr (t i)).val) test spec (fun _ => num H _)
  refine ⟨r,⟨v,?_⟩,w⟩
  intro j l y _ q
  obtain ⟨i,rfl⟩ := index R M l
  rw [v.1.single q (w i)]
  cases t i using WithTop.recTopCoe with
  | top => exact .inr rfl
  | coe j => exact .inl (idx R j)

theorem template_code (M : KP V) {t : Template k n} (b : Pattern (H:=H) t r) :
    Coded R.M t := by
  obtain ⟨s,hs⟩ := successor R
  let P := fun i x => Mem V x H.omega ∧ ((Graph.Entry V r i n.val ∧ x = (0 : Num V).val) ∨
    ∃ j, Mem V j n.val ∧ Graph.Entry V r i j ∧ Graph.Entry V s j x)
  have test : Def V (up {id} id) (fun z : U × U => P z.1 z.2) := by unfold P; kp_form
  apply encode R M (fun i => addr R.M (t i)) test
  intro i x
  have q := b.2 i
  have v := b.1.1.1
  generalize t i = j at q ⊢
  constructor
  · rintro ⟨m,(⟨l,rfl⟩|⟨y,k',l,w⟩)⟩
    · have a := v.single q l
      cases j using WithTop.recTopCoe with
      | top => rfl
      | coe a' => exact (M.no_self n.val (show Mem V n.val n.val from (show a'.val.val = n.val from a) ▸ idx R a')).elim
    obtain rfl := v.single q l
    cases j using WithTop.recTopCoe with
    | top => exact (M.no_self _ k').elim
    | coe j => exact congrArg Subtype.val ((hs j.val ⟨x,(H.numbers _).mpr m⟩).mp w)
  rintro rfl
  refine ⟨num H _,?_⟩
  cases j using WithTop.recTopCoe with
  | top => exact .inl ⟨q,rfl⟩
  | coe j => exact .inr ⟨_,idx R j,q,(hs j.val (R.M.S j.val)).mpr rfl⟩

variable [LinearOrder (X V E)] {e : Num V ≃ X V E} (c : Chart H E e)

include c in
theorem place_graph (M : KP V) (n d : Num V) : ∃ f, Placed (place R.M e n d) f := by
  obtain ⟨B⟩ := digits R.toRaw
  obtain ⟨l,hl⟩ := c.graph
  let P := fun i x => ∃ z, Mem V z H.omega ∧ B.At d.val i z ∧ Graph.Entry V l z x
  have test : Def V (up {id} id) (fun z : U × U => P z.1 z.2) := by
    unfold P Digits.At
    kp_form
  have spec (i : I n) (x : U) : P i.val.val x ↔ x = (place R.M e n d i).val := by
    have eq (z : Num V) : B.At d.val i.val.val z.val ↔ z = R.M.atIndex d i.val := by
      rw [B.at_iff,R.get]
    constructor
    · rintro ⟨z,m,a,b⟩
      let y : Num V := ⟨z,(H.numbers _).mpr m⟩
      rw [R5KReflector.place,← (eq y).mp a]
      exact (hl y _).mp b
    exact fun h => ⟨_,num H (R.M.atIndex d i.val),(eq _).mpr rfl,(hl _ _).mpr h⟩
  obtain ⟨f,v,w⟩ := column R M (fun i => (place R.M e n d i).val) test spec
    (fun _ => (place R.M e n d _).property)
  exact ⟨f,v.1,w⟩

include R c in
theorem place_iff (M : KP V) {F : I n → X V E} (d : Placed F f) (a : X V E) :
    R5KPoints.Place V n.val a.val f ↔ StrictMono F ∧ ∀ i, F i < a := by
  constructor
  · intro p
    refine ⟨fun i j l => (c.lt _ _).mpr (p.2 _ (idx R i) _ (idx R j)
      ((lt_iff R _ _).mp l) _ (p.1.2 _ _ (d.2 i)) _ (p.1.2 _ _ (d.2 j)) (d.2 i) (d.2 j)),
      fun i => (c.lt _ _).mpr (p.1.2 _ _ (d.2 i))⟩
  rintro ⟨mono,low⟩
  refine ⟨⟨d.1,?_⟩,?_⟩
  · intro i x b
    obtain ⟨z,m,q⟩ := b
    obtain ⟨_,_,l,p⟩ := d.1.1 z m
    obtain ⟨rfl,rfl⟩ := q.injective p
    obtain ⟨j,rfl⟩ := index R M l
    rw [d.1.single (show Graph.Entry V f j.val.val x from ⟨z,m,q⟩) (d.2 j)]
    exact (c.lt _ _).mp (low j)
  intro i l j w m x _ y _ s t
  obtain ⟨i',rfl⟩ := index R M l
  obtain ⟨j',rfl⟩ := index R M w
  rw [d.1.single s (d.2 i'),d.1.single t (d.2 j')]
  exact (c.lt _ _).mp (mono (show i' < j' from (lt_iff R _ _).mpr m))

include c in
theorem place_code (M : KP V) (m : ModelOf numberTruth (Eliminate.relation H) (Reals V))
    {a : X V E} (d : R5KPoints.Place V n.val a.val f) :
    ∃ z, Placed (place R.M e n z) f := by
  have at_i (i : I n) : ∃ x : X V E, Graph.Entry V f i.val.val x.val := by
    obtain ⟨x,l,q⟩ := Vec.read d.1 (idx R i)
    exact ⟨⟨x,c.ord.1 _ a.property _ l⟩,q⟩
  choose F p using at_i
  obtain ⟨z,h⟩ := tabulate R e m n F (c.place R M F d.1.1 p)
  exact ⟨z,by rw [h]; exact ⟨d.1.1,p⟩⟩

include R c in
theorem freeze_iff (M : KP V) {F G : I n → X V E} (b : Placed F f) (d : Placed G g)
    (a : X V E) : R5KPoints.Freeze V n.val a.val f g ↔ ∀ i, F i < a → G i = F i := by
  constructor
  · exact fun q i l => Subtype.ext (d.1.single (d.2 i)
      (q _ (idx R i) _ ((c.lt _ _).mp l) (b.2 i)))
  intro q j l x w y
  obtain ⟨i,rfl⟩ := index R M l
  obtain rfl := b.1.single (b.2 i) y
  rw [← q i ((c.lt _ _).mpr w)]
  exact d.2 i

end
end R5KDecode
