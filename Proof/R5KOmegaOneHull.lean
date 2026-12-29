import R5KOmegaOneRule

/-! 构造模型中遗传 Ω 小集的形成和选择。 -/
set_option autoImplicit false
noncomputable section
namespace R5KOmegaOneRule
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Formula Function BoundedDef
variable {U : Type} {V : Relation U} {A a w b g d t f m h x y : U}

structure Frame (V : Relation U) (w A : U) : Prop where
  kp : KP V
  construct : Constructible Truth.checks V
  least : Head.Omega V w
  first : FirstUncountable V A w

namespace Frame
variable [Nonempty U] (H : Frame V w A)
include H

theorem add (q : Injection V t A g) (p : Adjoins V t x b) : ∃ h, Injection V b A h := by
  obtain ⟨C⟩ := H.kp.packing H.least H.first
  let R := fun y i => (y = x ∧ Digit C C.leaf C.leaf i) ∨
    Mem V y t ∧ ∃ j, Mem V j A ∧ Graph.Entry V g y j ∧ Digit C C.node j i
  have e : Def V (up {id} id) (fun z : U × U => R z.1 z.2) := by unfold R; kp_form
  suffices s : Nonempty (Labeling V b A) from s.elim fun L => L.pin H.kp H.first.1
  refine ⟨R,e,?_,?_⟩
  · intro z u
    rcases (p z).mp u with l|rfl
    · obtain ⟨j,k,v⟩ := q.1 _ l
      obtain ⟨i,r⟩ := C.digit H.kp C.right k
      exact ⟨i,r.2.2.1,.inr ⟨l,j,k,v,r⟩⟩
    obtain ⟨i,r⟩ := C.digit H.kp C.left C.left
    exact ⟨i,r.2.2.1,.inl ⟨rfl,r⟩⟩
  intro y z i _ _ _ l k
  rcases l with ⟨l,u⟩|⟨_,j,_,v,u⟩ <;> rcases k with ⟨e,r⟩|⟨_,j',_,v',r⟩
  · exact l.trans e.symm
  · exact (C.diff (u.keys r).1).elim
  · exact (C.diff (r.keys u).1).elim
  obtain rfl := (u.keys r).2
  exact q.2.2 _ _ _ v v'

theorem sub (r : Head.Trans V t) (q : Injection V t A g) (s : Sub V x t) : Hered V A x := by
  obtain ⟨b,p⟩ := H.kp.adjoin t x
  obtain ⟨f,l⟩ := H.add q p
  refine ⟨b,f,?_,(p _).mpr (.inr rfl),l⟩
  intro y u z v
  apply (p _).mpr
  rcases (p _).mp u with k|rfl
  · exact .inl (r _ k _ v)
  exact .inl (s _ v)

theorem large : Hered V A A := by
  obtain ⟨g,k⟩ := H.kp.identity_injection (show Sub V A A from fun _ u => u)
  exact H.sub H.first.1.1 k (fun _ u => u)

theorem natural : Hered V A w := H.large.down (H.first.omega H.kp H.least)

-- 依据 KPLevels.Knit 的 Knitted.counted，将自然数编对换为 Ω 方块的内部单射。
theorem counted (K : Knitted V A a b h m d) (r : Injection V a A g) :
    ∃ f, Injection V d A f := by
  obtain ⟨C⟩ := H.kp.packing H.least H.first
  let R := fun y k => ∃x, Mem V x a ∧ ∃t, Mem V t m ∧ ∃f, Mem V f m ∧
    Carries V A b h x t f ∧ Mem V y t ∧ ∃i, Mem V i A ∧ ∃j, Mem V j A ∧
      Digit C i j k ∧ Graph.Entry V g x i ∧ Graph.Entry V f y j
  have test : Def V (up {id} id) (fun z : U × U => R z.1 z.2) := by unfold R; kp_form
  suffices u : Nonempty (Labeling V d A) from u.elim fun L => L.pin H.kp H.first.1
  refine ⟨R,test,?_,?_⟩
  · intro y p
    obtain ⟨x,x0,t,t0,f,f0,⟨s,s0,h0,e,v⟩,l⟩ := (K.union _).mp p
    obtain ⟨i,i0,u⟩ := r.1 _ x0
    obtain ⟨j,j0,z⟩ := v.2.2.1 _ l
    obtain ⟨k,q⟩ := C.digit H.kp i0 j0
    exact ⟨k,q.2.2.1,x,x0,t,t0,f,f0,⟨s,s0,h0,e,v⟩,l,i,i0,j,j0,q,u,z⟩
  rintro y y' k _ _ _ ⟨x,x0,t,_,f,_,⟨s,_,h0,e,v⟩,p,i,_,j,j0,a0,b0,c0⟩
    ⟨x',_,t',_,f',_,⟨s',_,h1,e',_⟩,p',i',_,j',_,a1,b1,c1⟩
  obtain ⟨rfl,rfl⟩ := a0.keys a1
  obtain rfl := r.2.2 _ _ _ b0 b1
  obtain rfl := K.uniform.2.1 x0 h0 h1
  obtain ⟨rfl,rfl⟩ := e.injective e'
  exact v.2.2.2.2 _ j0 _ p _ p' c0 c1

theorem close (q : Injection V a A g) (p : ∀ x, Mem V x a → Hered V A x) : Hered V A a := by
  obtain ⟨_,_,_,_,K⟩ := H.kp.knit H.construct p
  obtain ⟨_,t⟩ := H.counted K q
  exact H.sub K.trans t K.included

theorem double (e : KDouble V t x y) (u : Hered V A x) (v : Hered V A y) : Hered V A t := by
  obtain ⟨g,q⟩ := H.kp.double_counted H.least e
  apply H.close (q.widen (H.first.1.1 _ (H.first.omega H.kp H.least)))
  intro z m; rcases (e _).mp m with rfl|rfl <;> assumption

theorem pair (e : Graph.Pair V t x y) (u : Hered V A x) (v : Hered V A y) : Hered V A t := by
  obtain ⟨_,_,p,q,r⟩ := e
  exact H.double r (H.double p u u) (H.double q u v)

theorem by_cover {R : U → U → Prop} (u : Hered V A a)
    (s : ∀ y, Mem V y b → Hered V A y)
    (p : Def V (up {id} id) (fun z : U × U => R z.1 z.2))
    (t : ∀ y, Mem V y b → ∃ x, Mem V x a ∧ R x y) (e : SingleOn V a R) : Hered V A b := by
  obtain ⟨f,q⟩ := u.counted
  let P := fun y i => ∃ x, Mem V x a ∧ Graph.Entry V f x i ∧ R x y
  have d : Def V (up {id} id) (fun z : U × U => P z.1 z.2) := by
    apply dSome (.const _)
    apply Def.and
    · kp_form
    exact Stages.reindex p (.snd _ _) ((ident.fst id).fst id)
  have j : Nonempty (Labeling V b A) := by
    refine ⟨P,d,?_,?_⟩
    · intro y n
      obtain ⟨x,v,r⟩ := t _ n
      obtain ⟨i,k,l⟩ := q.1 _ v
      exact ⟨i,k,x,v,l,r⟩
    rintro y y' _ _ _ _ ⟨x,k,i,r⟩ ⟨x',_,i',r'⟩
    obtain rfl := q.2.2 _ _ _ i i'
    exact e k r r'
  obtain ⟨L⟩ := j
  obtain ⟨g,k⟩ := L.pin H.kp H.first.1
  exact H.close k s

theorem map (u : Hered V A a) (v : Hered V A b) (s : Graph.Surj V f a b) : Hered V A f := by
  let P := fun x p => ∃y, Mem V y b ∧ Graph.Pair V p x y ∧ Graph.Entry V f x y
  refine H.by_cover (R := P) u ?_ (by unfold P; kp_form) ?_ ?_
  · intro p l
    obtain ⟨x,y,k,e⟩ := s.1.1 _ l
    exact H.pair e (u.down k) (v.down ((s.2 _).mpr ⟨_,_,l,e⟩))
  · intro p l
    obtain ⟨x,y,k,e⟩ := s.1.1 _ l
    exact ⟨_,k,_,(s.2 _).mpr ⟨_,_,l,e⟩,e,_,l,e⟩
  rintro x _ u v ⟨y,_,q,r⟩ ⟨y',_,p,s0⟩
  obtain rfl := s.1.single r s0
  exact (H.kp.facts.pair_eq q).trans (H.kp.facts.pair_eq p).symm

theorem gather {P : U × U → Prop} (u : Hered V A a) (d : Def V (up {id} id) P)
    (s : ∀ x, Mem V x a → ∃ y, Hered V A y ∧ P (x,y)) :
    ∃ b, Hered V A b ∧ ∀ x, Mem V x a → ∃ y, Mem V y b ∧ P (x,y) := by
  let B := fun z : U × U => ∃ y, Mem V y z.2 ∧ ∃ t, Mem V t z.2 ∧ HCert V A y t ∧ P (z.1,y)
  have e : Def V (up {id} id) B := by
    apply dSome (.snd _ _)
    apply dSome ((Term.snd _ id).fst id)
    apply Def.and
    · exact check_HCert (.const _) ((Term.snd _ id).fst id) (.snd _ _)
    exact Stages.reindex d (((ident.fst id).fst id).fst id) ((Term.snd _ id).fst id)
  have all : ∀ x, Mem V x a → ∃ c, B (x,c) := by
    intro x m
    obtain ⟨y,h,l⟩ := s x m
    obtain ⟨t,k⟩ := H.kp.hered_iff.mp h
    obtain ⟨c,g⟩ := H.kp.facts.double y t
    exact ⟨c,y,(g _).mpr (.inl rfl),t,(g _).mpr (.inr rfl),k,l⟩
  obtain ⟨b,j⟩ := H.kp.collection e a all
  obtain ⟨r,v⟩ := H.kp.union b
  let R := fun x y => (∃ t, Mem V t r ∧ HCert V A y t) ∧ P (x,y)
  have w0 : Def V (up {id} id) (fun z : U × U => R z.1 z.2) := by
    apply Def.and _ d
    apply dSome (.const _)
    exact check_HCert (.const _) ((Term.snd _ id).fst id) (.snd _ _)
  have total : TotalOn V a R := by
    intro x m
    obtain ⟨c,k,y,_,t,p,q,l⟩ := j x m
    exact ⟨y,⟨t,(v _).mpr ⟨_,k,p⟩,q⟩,l⟩
  obtain ⟨z,f,q⟩ := H.kp.uniform H.construct w0 total
  obtain ⟨b',l⟩ := H.kp.range_of a z f
  refine ⟨b',H.by_cover (R := Graph.Entry V f) u ?_ (Def.entry (.const _) (ident.fst _) (.snd _ _))
    (fun _ k => ((l _).mp k).2) q.2.1,?_⟩
  · intro y k
    obtain ⟨_,x,_,i⟩ := (l _).mp k
    obtain ⟨t,_,p⟩ := (q.2.2 x y i).2.2.1
    exact H.kp.hered_iff.mpr ⟨t,p⟩
  intro x m
  obtain ⟨y,k,i⟩ := q.1 x m
  exact ⟨y,(l _).mpr ⟨k,_,m,i⟩,(q.2.2 _ _ i).2.2.2⟩
end Frame
end R5KOmegaOneRule
