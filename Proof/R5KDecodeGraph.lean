import R5KPointsData
import R5KVectorDigits
import R5KReflectorTemplate
import R5KLabelBase

/-! 用内模型的数码图、后继图和截段枚举图，按坐标读取键。 -/
set_option autoImplicit false
namespace R5KDecode
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA Second Function BoundedDef GapStudy.Separation
open R5KReflector R5KVector
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}

abbrev X (V : Relation U) (E : U) := {x : U // Mem V x E}

abbrev Chart (H : HeadData V) (E : U) [LinearOrder (X V E)] (e : Num V ≃ X V E) :=
  R5KLabel.Book H E e

variable [LinearOrder (Num V)] [Zero (Num V)] {k n : Num V} {E u a : U}
  (R : RawModel (Eliminate.relation H)) (D : Stage V H.height k.val)

def val (D : Stage V H.height k.val) (x : WithTop (X V E)) : U :=
  WithTop.recTopCoe D.labels (fun y => y.val) x

def Rep (D : Stage V H.height k.val) (E : U) (q : Key k (X V E)) (r : U) :=
  Mem V r D.keys ∧ ∀ i : I k, Graph.Entry V r i.val.val (val D (q i))

def T (D : Stage V H.height k.val) (E g : U) (q : Key k (X V E)) (x y : X V E) :=
  ∃ r, Rep D E q r ∧ R5KPoints.Edge V D.d g r x.val y.val

include R in
theorem lt_iff (x y : Num V) : x < y ↔ Mem V x.val y.val := by
  rw [← less H x y,R.less]

include R in
theorem idx (i : I n) : Mem V i.val.val n.val := (lt_iff R _ _).mp i.property

section
omit [LinearOrder (Num V)] [Zero (Num V)]
theorem omega_eq : D.C.omega = H.omega :=
  D.C.ext _ _ fun _ => ⟨D.C.least.2 _ H.least.1 _,H.least.2 _ D.C.least.1 _⟩

theorem num (H : HeadData V) (x : Num V) : Mem V x.val H.omega := (H.numbers _).mp x.property

theorem label (hi : Mem V u H.height) (h : Check.Succ V u E) (x : X V E) :
    Mem V x.val D.labels := (D.label _).mpr (.inl (R5KLabel.below hi h x.property))

theorem in_alpha (hi : Mem V u H.height) (h : Check.Succ V u E) (x : WithTop (X V E)) :
    Mem V (val D x) D.alphabet := by
  cases x using WithTop.recTopCoe with
  | top => exact D.top
  | coe y => exact (D.alpha _).mpr (.inl (label D hi h y))

end
variable [Nonempty U]

include R in
theorem index (M : KP V) {i : U} (m : Mem V i n.val) : ∃ j : I n, j.val.val = i := by
  let x : Num V := ⟨i,(H.numbers _).mpr ((M.omega_ord H.least).1 _ (num H n) _ m)⟩
  exact ⟨⟨x,(lt_iff R _ _).mpr m⟩,rfl⟩

include R in
/-- 图存在需要一个有界定义。 -/
theorem column (M : KP V) (f : I n → U) {P : U → U → Prop}
    (d : Def V (up {id} id) (fun z : U × U => P z.1 z.2))
    (s : ∀ i : I n, ∀ x, P i.val.val x ↔ x = f i) (l : ∀ i, Mem V (f i) a) :
    ∃ g, Vec V a n.val g ∧ ∀ i : I n, Graph.Entry V g i.val.val (f i) := by
  have t : TotalOn V n.val P := by
    intro j m
    obtain ⟨i,rfl⟩ := index R M m
    exact ⟨_,(s i _).mpr rfl⟩
  have v : SingleOn V n.val P := by
    intro j m x y p q
    obtain ⟨i,rfl⟩ := index R M m
    exact ((s i _).mp p).trans ((s i _).mp q).symm
  have w (j x) (m : Mem V j n.val) (p : P j x) : Mem V x a := by
    obtain ⟨i,rfl⟩ := index R M m
    exact ((s i _).mp p).symm ▸ l i
  obtain ⟨g,b,e⟩ := make_vec M (.bounded d) t v w
  exact ⟨g,b,fun i => (e _ _).mpr ⟨idx R i,(s i _).mpr rfl⟩⟩
include R in
theorem encode (M : KP V) (f : I n → Num V) {P : U → U → Prop}
    (d : Def V (up {id} id) (fun z : U × U => P z.1 z.2))
    (s : ∀ i : I n, ∀ x, P i.val.val x ↔ x = (f i).val) :
    ∃ c, ∀ i : I n, R.M.atIndex c i.val = f i := by
  obtain ⟨g,b,e⟩ := column R M (fun i => (f i).val) d s (fun i => num H (f i))
  obtain ⟨c,p⟩ := code_vec M R.toRaw n b
  exact ⟨c,fun i => by rw [← R.get]; exact Subtype.ext (b.1.single (p _ (idx R i)) (e i))⟩

omit [Nonempty U] in
theorem successor (R : RawModel (Eliminate.relation H)) :
    ∃ s, ∀ i j : Num V, Graph.Entry V s i.val j.val ↔ j = R.M.S i := by
  obtain ⟨s,t⟩ := test_graph H Raw.succIndex
  exact ⟨s,fun i j => (t _ _).trans (by rw [R.succ_graph,R.s])⟩

variable [LinearOrder (X V E)] {e : Num V ≃ X V E} (c : Chart H E e)

def Read (B : Digits R.toRaw) (s l d i x : U) : Prop :=
  (B.At d i (0 : Num V).val ∧ x = D.labels) ∨
    ∃ j, Mem V j H.omega ∧ ∃ z, Mem V z H.omega ∧
    Graph.Entry V s j z ∧ B.At d i z ∧ Graph.Entry V l j x

omit [Nonempty U] [LinearOrder (X V E)] in
theorem read_iff (B : Digits R.toRaw) {s l : U}
    (hs : ∀ i j : Num V, Graph.Entry V s i.val j.val ↔ j = R.M.S i)
    (hl : ∀ i : Num V, ∀ x : U, Graph.Entry V l i.val x ↔ x = (e i).val)
    (d : Num V) (i : I k) (x : U) : Read R D B s l d.val i.val.val x ↔
      x = val D (key R.M e k d i) := by
  have eq (z : Num V) : B.At d.val i.val.val z.val ↔ z = R.M.atIndex d i.val := by
    rw [B.at_iff,R.get]
  unfold key
  constructor
  · rintro (⟨p,rfl⟩|⟨j,m,z,w,q,p,v⟩)
    · rw [← (eq 0).mp p,digit_zero]; rfl
    let a : Num V := ⟨j,(H.numbers _).mpr m⟩
    let b : Num V := ⟨z,(H.numbers _).mpr w⟩
    rw [← (eq b).mp p,(hs a b).mp q,digit_succ]
    exact (hl a _).mp v
  rintro rfl
  rcases OmegaY.PTO.Sentence.Local.split_num R.M (R.M.atIndex d i.val) with p|⟨a,p⟩
  · exact .inl ⟨(eq _).mpr p,by rw [← p,digit_zero]; rfl⟩
  exact .inr ⟨_,num H a,_,num H (R.M.S a),(hs _ _).mpr rfl,(eq _).mpr p,
    (hl a _).mpr (by rw [← p,digit_succ]; rfl)⟩

include c in
theorem key_rep (hi : Mem V u H.height) (h : Check.Succ V u E) (d : Num V) :
    ∃ q, Rep D E (key R.M e k d) q := by
  obtain ⟨B⟩ := digits R.toRaw
  obtain ⟨s,hs⟩ := successor R
  obtain ⟨l,hl⟩ := c.graph
  have test : Def V (up {id} id) (fun z : U × U => Read R D B s l d.val z.1 z.2) := by
    unfold Read Digits.At
    kp_form
  obtain ⟨q,v,r⟩ := column R D.C.kp (fun i => val D (key R.M e k d i)) test
    (read_iff R D B hs hl d) (fun _ => in_alpha D hi h _)
  exact ⟨q,(D.key _).mpr v,r⟩

include c in
theorem keys (hi : Mem V u H.height) (h : Check.Succ V u E) :
    ∃ r, ∀ i : Num V, ∀ q : U, Graph.Entry V r i.val q ↔ Rep D E (key R.M e k i) q := by
  obtain ⟨B⟩ := digits R.toRaw
  obtain ⟨s,hs⟩ := successor R
  obtain ⟨l,hl⟩ := c.graph
  let P := fun d q => ∀ i, Mem V i k.val → ∀ x, Mem V x D.alphabet →
    Read R D B s l d i x → Graph.Entry V q i x
  have test : Def V (up {id} id) (fun z : U × U => P z.1 z.2) := by
    unfold P Read Digits.At
    kp_form
  obtain ⟨r,t⟩ := D.C.kp.relation H.omega D.keys (R:=P) (.bounded test)
  refine ⟨r,fun d q => (t _ _).trans ?_⟩
  constructor
  · exact fun ⟨_,b,v⟩ => ⟨b,fun i => v _ (idx R i) _ (in_alpha D hi h _)
      ((read_iff R D B hs hl d i _).mpr rfl)⟩
  rintro ⟨b,v⟩
  refine ⟨num H d,b,?_⟩
  intro j m x _ p
  obtain ⟨i,rfl⟩ := index R D.C.kp m
  rw [(read_iff R D B hs hl d i _).mp p]
  exact v i

end
end R5KDecode
