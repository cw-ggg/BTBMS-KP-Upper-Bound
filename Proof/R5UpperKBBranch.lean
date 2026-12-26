import R5UpperKBOrder

/-! 从内部降列的值域按任意内部深度稳定前缀，在模型中切出整条分支。 -/
set_option autoImplicit false
namespace R5UpperKB
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef
variable {U : Type} {V : Relation U} {w r d g x y z i j a b : U}

structure Stream (V : Relation U) (w f : U) : Prop where
  graph : Graph.OnDomain V f w
  range : ∀ i a, Graph.Entry V f i a → Mem V a w

structure Branch (T : Words V w) (f : U) : Prop extends Stream V w f where
  initial : ∀ i, Mem V i w → ∃ x, Mem V x w ∧ Mem V x T.good ∧
    ∀ j, Mem V j i → Graph.Entry V f j (T.letter x j)

structure Range (S : Words V w) (r d : U) : Prop where
  sub : Sub V d w
  nonempty : ∃ x, Mem V x d
  pred : ∀ x, Mem V x d → ∃ y, Mem V y d ∧ Graph.Entry V r y x
  good : ∀ x, Mem V x d → Mem V x S.good

namespace Words
variable [Nonempty U] (H : Core V) (S : Words V H.omega)

theorem fall_range (read : S.Compare r) (h : Fall V H.omega H.omega r g) :
    ∃ d, Range S r d := by
  obtain ⟨d,k⟩ := H.kp.separate H.omega
    (P:=fun x => ∃i, Mem V i H.omega ∧ Graph.Entry V g i x) (by kp_form)
  have sub : Sub V d H.omega := fun _ e => ((k _).mp e).1
  obtain ⟨i,m,_⟩ := H.least.1.1
  obtain ⟨x,t,_⟩ := h.1.2 _ m
  have pred : ∀ x, Mem V x d → ∃ y, Mem V y d ∧ Graph.Entry V r y x := by
    intro y u
    obtain ⟨_,l,p,e⟩ := (k _).mp u
    obtain ⟨j,q,s⟩ := H.least.1.2 _ p
    obtain ⟨z,v,_⟩ := h.1.2 _ q
    exact ⟨z,(k _).mpr ⟨h.2.1 _ _ v,j,q,v⟩,h.2.2 _ _ _ _ s e v⟩
  refine ⟨d,sub,⟨x,(k _).mpr ⟨h.2.1 _ _ t,i,m,t⟩⟩,pred,?_⟩
  intro y u
  by_contra n
  let P := fun z => Mem V z d ∧ ¬Mem V z S.good
  have p : Def V {id} P := by unfold P; kp_form
  obtain ⟨a,⟨a0,a1⟩,least⟩ := H.kp.minimal (.small p) ⟨y,u,n⟩
  obtain ⟨b,b0,l⟩ := pred _ a0
  obtain ⟨b1,v⟩ := ((read b a (sub _ b0) (sub _ a0)).mp l).resolve_right fun t => a1 t.2.1
  exact least _ (v.resolve_left a1) ⟨b0,b1⟩

theorem digit_le (m : Mem V i H.omega) (e : S.Agree x y i) (p : S.Lex x y) :
    Upto V (S.letter y i) (S.letter x i) := by
  obtain ⟨k,mk,f,t⟩ := p
  rcases H.kp.compare (numOrd H mk) (numOrd H m) with h|h|h
  · rw [e k h] at t
    exact (H.kp.no_self _ t).elim
  · subst k; exact .inl t
  exact .inr (f _ h)

theorem not_stop (m : Mem V i H.omega) (mx : Mem V x H.omega) (my : Mem V y H.omega)
    (e : S.Agree x y i) (eq : S.letter x i = S.letter y i) (p : S.Lex x y) :
    Mem V (S.letter y i) H.omega := by
  refine (S.bound _ _ my m).resolve_right ?_
  intro stop
  obtain ⟨k,mk,_,t⟩ := p
  rcases H.kp.compare (numOrd H mk) (numOrd H m) with h|h|h
  · rw [e k h] at t; exact H.kp.no_self _ t
  · subst k; rw [eq] at t; exact H.kp.no_self _ t
  · rw [S.stop _ _ _ mx m mk h (eq.trans stop),S.stop _ _ _ my m mk h stop] at t; exact H.kp.no_self _ t

end Words

namespace Range
variable [Nonempty U] (H : Core V) {S : Words V H.omega} (D : Range S r d)
variable (read : S.Compare r)
include D read

omit [Nonempty U] in
theorem lex (u : Mem V x d) (v : Mem V y d) (p : Graph.Entry V r x y) : S.Lex x y :=
  (((read _ _ (D.sub _ u) (D.sub _ v)).mp p).resolve_left (fun k => k.1 (D.good _ u))).2.2

theorem trans (u : Mem V x d) (v : Mem V y d) (t : Mem V z d)
    (p : Graph.Entry V r x y) (q : Graph.Entry V r y z) : Graph.Entry V r x z :=
  (Words.linear H S read).trans _ _ _ (D.sub _ u) (D.sub _ v) (D.sub _ t) p q

theorem common (u : Mem V x d) (v : Mem V y d) :
    ∃ z, Mem V z d ∧ Graph.Entry V r z x ∧ Graph.Entry V r z y := by
  rcases (Words.linear H S read).total _ _ (D.sub _ u) (D.sub _ v) with h|h|h
  · obtain ⟨z,t,p⟩ := D.pred _ u
    exact ⟨z,t,p,D.trans H read t u v p h⟩
  · subst y
    obtain ⟨z,t,p⟩ := D.pred _ u
    exact ⟨z,t,p,p⟩
  obtain ⟨z,t,p⟩ := D.pred _ v
  exact ⟨z,t,D.trans H read t v u p h,p⟩

def Stable (S : Words V w) (r d i : U) :=
  ∃ x, Mem V x d ∧ ∀ y, Mem V y d → Graph.Entry V r y x → S.Agree y x i

theorem extend (m : Mem V i H.omega) (a : Stable S r d i) (s : Check.Succ V i j) :
    Stable S r d j := by
  obtain ⟨x,u,eq⟩ := a
  let P := fun b => ∃ y, Mem V y d ∧ Graph.Entry V r y x ∧
    ∃ f, Mem V f S.box ∧ Graph.Entry V S.rows y f ∧ Graph.Entry V f i b
  have f : Def V {id} P := by unfold P; kp_form
  obtain ⟨t,t0,t1⟩ := D.pred _ u
  have ex : ∃ b, P b := ⟨_,t,t0,t1,(S.read _ _ _ (D.sub _ t0) m).mpr rfl⟩
  obtain ⟨b,⟨y,v,p,h⟩,least⟩ := H.kp.minimal (.small f) ex
  obtain rfl := (S.read _ _ _ (D.sub _ v) m).mp h
  refine ⟨y,v,?_⟩
  intro z l q
  have q' := D.trans H read l v u q p
  have e : S.Agree z y i := fun k h => (eq _ l q' _ h).trans (eq _ v p _ h).symm
  intro k h
  rcases (s k).mp h with n|rfl
  · exact e k n
  exact (Words.digit_le H S m e (D.lex H read l v q)).resolve_left fun bad =>
    least _ bad ⟨z,l,q',(S.read _ _ _ (D.sub _ l) m).mpr rfl⟩

set_option maxHeartbeats 900000 in
theorem stable : ∀ i, Mem V i H.omega → Stable S r d i := by
  obtain ⟨cap,c⟩ := H.kp.successor H.omega
  let P := fun i => Mem V i H.omega →
    ∃ x, Mem V x d ∧ ∀ y, Mem V y d → Graph.Entry V r y x → ∀ k, Mem V k i →
      ∃ a, Mem V a cap ∧
        (∃ f, Mem V f S.box ∧ Graph.Entry V S.rows y f ∧ Graph.Entry V f k a) ∧
        (∃ f, Mem V f S.box ∧ Graph.Entry V S.rows x f ∧ Graph.Entry V f k a)
  have bd : Def V {id} P := by unfold P; kp_form
  have defn : Def V {id} (fun i => Mem V i H.omega → Stable S r d i) := by
    apply bd.congr
    intro i
    constructor
    · intro p m
      obtain ⟨x,u,e⟩ := p m
      refine ⟨x,u,?_⟩
      intro y v h k l
      obtain ⟨a,_,p,q⟩ := e y v h k l
      have n := H.ord.1 _ m _ l
      exact ((S.read _ _ _ (D.sub _ v) n).mp p).trans ((S.read _ _ _ (D.sub _ u) n).mp q).symm
    intro p m
    obtain ⟨x,u,e⟩ := p m
    refine ⟨x,u,?_⟩
    intro y v h k l
    have n := H.ord.1 _ m _ l
    exact ⟨_,(c _).mpr (S.bound _ _ (D.sub _ u) n),
      (S.read _ _ _ (D.sub _ v) n).mpr (e _ v h _ l),(S.read _ _ _ (D.sub _ u) n).mpr rfl⟩
  intro i m
  refine H.kp.nat_induct H.least (.small defn) ?_ ?_ i m m
  · intro z empty _
    obtain ⟨x,u⟩ := D.nonempty
    exact ⟨x,u,fun _ _ _ k h => (empty k h).elim⟩
  intro j n e k s _
  exact D.extend H read n (e n) s

def Limit (S : Words V w) (r d i b : U) :=
  ∃ x, Mem V x d ∧ ∀ y, Mem V y d → Graph.Entry V r y x → S.letter y i = b

theorem value (m : Mem V i H.omega) : ∃ b, Mem V b H.omega ∧ Limit S r d i b := by
  obtain ⟨j,n,s⟩ := H.least.1.2 _ m
  obtain ⟨x,u,h⟩ := D.stable H read j n
  obtain ⟨y,v,p⟩ := D.pred _ u
  have e : S.Agree y x i := fun k l => h _ v p k ((s _).mpr (.inl l))
  have t := Words.not_stop H S m (D.sub _ v) (D.sub _ u) e
    (h _ v p i ((s _).mpr (.inr rfl))) (D.lex H read v u p)
  exact ⟨_,t,x,u,fun z l q => h _ l q i ((s _).mpr (.inr rfl))⟩

theorem single (p : Limit S r d i a) (q : Limit S r d i b) : a = b := by
  obtain ⟨x,u,h⟩ := p
  obtain ⟨y,v,k⟩ := q
  obtain ⟨z,l,t,s⟩ := D.common H read u v
  exact (h z l t).symm.trans (k z l s)

theorem branch : ∃ f, Branch S f := by
  let R := fun i b => ∃ x, Mem V x d ∧ ∀ y, Mem V y d → Graph.Entry V r y x →
    ∃ f, Mem V f S.box ∧ Graph.Entry V S.rows y f ∧ Graph.Entry V f i b
  obtain ⟨g,q⟩ := H.kp.relation H.omega H.omega (R:=R) (D1.bounded (by unfold R; kp_form))
  obtain ⟨f,c,t⟩ := H.kp.clean H.omega H.omega g
  have eq (i b) : Graph.Entry V f i b ↔ Mem V i H.omega ∧ Mem V b H.omega ∧ Limit S r d i b := by
    rw [t,q]
    constructor
    · rintro ⟨m,n,_,_,x,u,h⟩
      exact ⟨m,n,x,u,fun y v e => (S.read _ _ _ (D.sub _ v) m).mp (h y v e)⟩
    rintro ⟨m,n,x,u,h⟩
    exact ⟨m,n,m,n,x,u,fun y v e => (S.read _ _ _ (D.sub _ v) m).mpr (h y v e)⟩
  refine ⟨f,⟨⟨c,?_⟩,fun _ _ a => ((eq _ _).mp a).2.1⟩,?_⟩
  · intro i m
    obtain ⟨b,n,l⟩ := D.value H read m
    exact ⟨b,(eq _ _).mpr ⟨m,n,l⟩,fun _ h => D.single H read ((eq _ _).mp h).2.2 l⟩
  intro i m
  obtain ⟨x,u,h⟩ := D.stable H read i m
  refine ⟨x,D.sub _ u,D.good _ u,?_⟩
  intro j l
  have n := H.ord.1 _ m _ l
  have a : Limit S r d j (S.letter x j) := ⟨x,u,fun _ v e => h _ v e _ l⟩
  obtain ⟨b,p,k⟩ := D.value H read n
  exact (eq _ _).mpr ⟨n,D.single H read k a ▸ p,a⟩

end Range

theorem extract [Nonempty U] (H : Core V) {S : Words V H.omega} (read : S.Compare r)
    (h : Fall V H.omega H.omega r g) : ∃ f, Branch S f := by
  obtain ⟨_,D⟩ := Words.fall_range H S read h
  exact D.branch H read

end R5UpperKB
