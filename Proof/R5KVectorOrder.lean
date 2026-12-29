import R5KVectorMin

/-! The labels include the fixed endpoint. Its successor serves as the separate
largest digit. The one-band stage set is a Cartesian product in the model. -/
namespace R5KVector
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef GapStudy.Separation
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {b n i j l f g h s t : U}

def Before (V : Relation U) (L K a n s t : U) :=
  ∃ i, Mem V i L ∧ ∃ f, Mem V f K ∧ Graph.Pair V s i f ∧
  ∃ j, Mem V j L ∧ ∃ g, Mem V g K ∧ Graph.Pair V t j g ∧
    (Mem V i j ∨ i=j ∧ Earlier V a n f g)

theorem check_Before [Nonempty U] (L K a n : U) :
    Def V (up {id} id) (fun z : U × U => Before V L K a n z.1 z.2) := by
  unfold Before
  kp_form
  apply check_Earlier <;> kp_form

structure Stage (V : Relation U) (b n : U) where
  C : GapStudy.Separation.Core V
  ord : Head.Ord V b
  len : Mem V n C.omega
  labels : U
  alphabet : U
  keys : U
  d : U
  r : U
  label : Check.Succ V b labels
  alpha : Check.Succ V labels alphabet
  key : ∀ f, Mem V f keys ↔ Vec V alphabet n f
  dom : ∀ s, Mem V s d ↔ ∃ i, Mem V i labels ∧ ∃ f, Mem V f keys ∧ Graph.Pair V s i f
  rel : ∀ s t, Graph.Entry V r s t ↔ Mem V s d ∧ Mem V t d ∧ Before V labels keys alphabet n s t

theorem build [Nonempty U] (C : GapStudy.Separation.Core V) (o : Head.Ord V b)
    (k : Mem V n C.omega) : Nonempty (Stage V b n) := by
  obtain ⟨L,p⟩ := C.kp.successor b
  obtain ⟨a,q⟩ := C.kp.successor L
  obtain ⟨K,t⟩ := vectors C a k
  obtain ⟨d,u⟩ := C.kp.product L K
  obtain ⟨r,v⟩ := C.kp.relation d d (R:=Before V L K a n) (.bounded (check_Before L K a n))
  exact ⟨C,o,k,L,a,K,d,r,p,q,t,u,v⟩

theorem marked [Nonempty U] (m : Schema.Models V Schema.Marked) (H : HeadData V)
    (k : Num V) : Nonempty (Stage V H.height k.val) :=
  build ⟨(Schema.marked_models.mp m).1,H.omega,H.least⟩ H.height_ord ((H.numbers _).mp k.property)

namespace Stage
variable (D : Stage V b n)

theorem label_ord : Head.Ord V D.labels := KP.succ_ord D.ord D.label
theorem alpha_ord : Head.Ord V D.alphabet := KP.succ_ord D.label_ord D.alpha
theorem endpoint : Mem V b D.labels := (D.label b).mpr (.inr rfl)
theorem top : Mem V D.labels D.alphabet := (D.alpha _).mpr (.inr rfl)

theorem has (u : Mem V i D.labels) (v : Mem V f D.keys) (p : Graph.Pair V s i f) :
    Mem V s D.d := (D.dom _).mpr ⟨_,u,_,v,p⟩

theorem cmp (u : Mem V s D.d) (v : Mem V t D.d)
    (p : Graph.Pair V s i f) (q : Graph.Pair V t j g) :
    Graph.Entry V D.r s t ↔ Mem V i j ∨ i=j ∧ Earlier V D.alphabet n f g := by
  refine (D.rel _ _).trans ?_
  constructor
  · rintro ⟨_,_,_,_,_,_,x,_,_,_,_,y,z⟩
    obtain ⟨rfl,rfl⟩ := x.injective p
    obtain ⟨rfl,rfl⟩ := y.injective q
    exact z
  intro z
  obtain ⟨_,w,_,k,x⟩ := (D.dom _).mp u
  obtain ⟨_,l,_,m,y⟩ := (D.dom _).mp v
  obtain ⟨rfl,rfl⟩ := x.injective p
  obtain ⟨rfl,rfl⟩ := y.injective q
  exact ⟨u,v,_,w,_,k,x,_,l,_,m,y,z⟩

variable [Nonempty U]
include D in
theorem len_ord : Head.Ord V n := PairLex.member_ord D.C.ord D.len

theorem linear : Linear V D.d D.r := by
  have M := D.C.kp
  constructor
  · intro s u e
    obtain ⟨i,_,f,k,p⟩ := (D.dom _).mp u
    rcases (D.cmp u u p p).mp e with l|⟨_,l⟩
    · exact M.no_self _ l
    exact Earlier.irrefl M ((D.key _).mp k) l
  · intro s t z u v w e l
    obtain ⟨i,_,f,_,p⟩ := (D.dom _).mp u
    obtain ⟨j,_,g,k,q⟩ := (D.dom _).mp v
    obtain ⟨m,h,y,_,r⟩ := (D.dom _).mp w
    apply (D.cmp u w p r).mpr
    rcases (D.cmp u v p q).mp e with a|⟨rfl,a⟩ <;>
      rcases (D.cmp v w q r).mp l with c|⟨rfl,c⟩
    · exact .inl (D.label_ord.2 _ h _ c _ a)
    · exact .inl a
    · exact .inl c
    exact .inr ⟨rfl,Earlier.trans M D.alpha_ord D.len_ord ((D.key _).mp k) a c⟩
  intro s t u v
  obtain ⟨i,h,f,k,p⟩ := (D.dom _).mp u
  obtain ⟨j,l,g,m,q⟩ := (D.dom _).mp v
  rw [D.cmp u v p q,D.cmp v u q p]
  rcases M.compare (PairLex.member_ord D.label_ord h) (PairLex.member_ord D.label_ord l) with a|rfl|a
  · exact .inl (.inl a)
  · rcases compare_vec M D.alpha_ord D.len_ord ((D.key _).mp k) ((D.key _).mp m) with z|rfl|z
    · exact .inl (.inr ⟨rfl,z⟩)
    · exact .inr (.inl (D.C.same_pair p q))
    exact .inr (.inr (.inr ⟨rfl,z⟩))
  exact .inr (.inr (.inl a))

end Stage
end
end R5KVector
