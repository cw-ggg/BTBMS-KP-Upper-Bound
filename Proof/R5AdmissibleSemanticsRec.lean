import KPLevels.RealUpper

/-! 改编自 IBLP-PTO-Lean 的 KPLevels/Recursor.lean、Solve.lean。
把有界查询推广到正反均有 Σ₁ 证书的查询。证书本身不必有预先给定的共同界。 -/
namespace R5AdmissibleSemantics
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
variable {U X : Type} {V : Relation U} {Γ : Set (X → U)} {u v : X → U}
  {a b d f g h i j r s : U}

structure Rule (V : Relation U) (d r a : U) where
  op : U → U → U → Prop
  delta : ∀ {Y : Type} {Δ : Set (Y → U)} {l m n : Y → U},
    Term Δ l → Term Δ m → Term Δ n → D1 V Δ (fun z => op (l z) (m z) (n z))
  past : ∀ ⦃i x g h⦄, Mem V i d → Mem V x a →
    (∀j, Mem V j d → Graph.Entry V r j i → ∀y, Mem V y a →
      (Graph.Entry V g j y ↔ Graph.Entry V h j y)) → (op i x g ↔ op i x h)

namespace Rule
variable (R : Rule V d r a) (M : KP V) [Nonempty U] (e : Linear V d r) (k0 : Rank V d r b f)

def Rows (s g : U) := ∀i, Mem V i s → ∀x, Mem V x a → (Graph.Entry V g i x ↔ R.op i x g)

def Through (i g : U) := ∀j, Mem V j d → AtMost V r j i →
  ∀x, Mem V x a → (Graph.Entry V g j x ↔ R.op j x g)

include M in
theorem through_delta (l : Term Γ u) (n : Term Γ v) :
    D1 V Γ (fun z => R.Through (u z) (v z)) := by
  unfold Through
  apply D1.all M (.const d)
  apply D1.imp M (D1.bounded (by kp_form))
  apply D1.all M (.const a)
  apply D1.iff M (D1.bounded (by kp_form))
  exact R.delta ((Term.snd _ id).fst id) (.snd _ _) ((n.fst id).fst id)

omit [Nonempty U] in
theorem cut (h : R.Through i g) (e : Linear V d r) (m : Mem V i d)
    (t : Mem V j d) (p : AtMost V r j i) : R.Through j g := by
  intro k u v
  rcases v with v|rfl
  · exact h k u (.inl (p.down e m t u v))
  exact h _ u p

include M e k0
theorem same (p : R.Through i g) (q : R.Through i h) (m : Mem V i d) :
    ∀x, Mem V x a → (Graph.Entry V g i x ↔ Graph.Entry V h i x) := by
  have d0 : Def V {id} (fun j => AtMost V r j i → ∀x, Mem V x a →
      (Graph.Entry V g j x ↔ Graph.Entry V h j x)) := by kp_form
  refine k0.induction M (.small d0) ?_ i m (.inr rfl)
  intro j t ih u x v
  exact (p _ t u _ v).trans ((R.past t v (fun k l y => ih _ l y (.inl (u.down e m t l y)))).trans
    (q _ t u _ v).symm)

theorem assemble (k : Sub V s d)
    (down : ∀i, Mem V i s → ∀j, Mem V j d → Graph.Entry V r j i → Mem V j s)
    (exists_for : ∀i, Mem V i s → ∃g, R.Through i g) :
    ∃g, R.Rows s g := by
  obtain ⟨c,z⟩ := E1.collect M (R.through_delta M (ident.fst id) (.snd _ _)).1 s exists_for
  let P := fun i x => ∃h, Mem V h c ∧ R.Through i h ∧ Graph.Entry V h i x
  obtain ⟨g,t⟩ := M.relation s a (R:=P) (by
    unfold P
    apply D1.some M (.const c)
    exact D1.and M (R.through_delta M ((ident.fst id).fst id) (.snd _ _)) (D1.bounded (by kp_form)))
  have cur {i h} (m : Mem V i s) (p : R.Through i h) :
      ∀x, Mem V x a → (Graph.Entry V g i x ↔ Graph.Entry V h i x) := by
    intro x v
    refine (t _ _).trans ?_
    constructor
    · rintro ⟨_,_,u,_,q,l⟩
      exact (R.same M e k0 q p (k _ m) _ v).mp l
    intro u
    obtain ⟨h',w,q⟩ := z _ m
    exact ⟨m,v,_,w,q,(R.same M e k0 p q (k _ m) _ v).mp u⟩
  refine ⟨g,?_⟩
  intro i m x v
  obtain ⟨h,_,p⟩ := z _ m
  refine (cur m p x v).trans ((p _ (k _ m) (.inr rfl) x v).trans ?_)
  apply R.past (k _ m) v
  intro j l q y u
  exact (cur (down _ m _ l q) (R.cut p e (k _ m) l (.inl q)) y u).symm

theorem extend (m : Mem V i d)
    (prev : ∀j, Mem V j d → Graph.Entry V r j i → ∃h, R.Through j h) :
    ∃h, R.Through i h := by
  obtain ⟨s,u⟩ := M.separate d (Def.entry (.const r) ident (.const i))
  have k : Sub V s d := fun _ m => ((u _).mp m).1
  have down : ∀j, Mem V j s → ∀k, Mem V k d → Graph.Entry V r k j → Mem V k s :=
    fun _ v _ w q => (u _).mpr ⟨w,e.trans _ _ _ w (k _ v) m q ((u _).mp v).2⟩
  obtain ⟨g,t⟩ := R.assemble M e k0 k down
    (fun _ h => prev _ (k _ h) ((u _).mp h).2)
  let P := fun j x => (Mem V j s ∧ Graph.Entry V g j x) ∨ (j=i ∧ R.op i x g)
  obtain ⟨h,v⟩ := M.relation d a (R:=P) (by
    unfold P
    exact D1.or M (D1.bounded (by kp_form)) (D1.and M (D1.bounded (by kp_form))
      (R.delta (.const _) (.snd _ _) (.const _))))
  have old {j} (n : Mem V j s) (x) (y : Mem V x a) :
      Graph.Entry V h j x ↔ Graph.Entry V g j x := by
    refine (v _ _).trans ?_
    have ne : j≠i := fun t => e.irrefl i m (t ▸ ((u _).mp n).2)
    exact ⟨fun f => (f.2.2.resolve_right (fun t => ne t.1)).2,
      fun p => ⟨k _ n,y,.inl ⟨n,p⟩⟩⟩
  refine ⟨h,?_⟩
  intro j l q x r0
  have op : R.op j x h ↔ R.op j x g :=
    R.past l r0 (fun z w r => old ((u _).mpr ⟨w,q.down e m l w r⟩))
  refine Iff.trans ?_ op.symm
  rcases q with p|rfl
  · have n := (u _).mpr ⟨l,p⟩
    exact (old n _ r0).trans (t _ n _ r0)
  refine (v _ _).trans ?_
  exact ⟨fun s => (s.2.2.resolve_left (fun m => e.irrefl _ l ((u _).mp m.1).2)).2,
    fun t => ⟨l,r0,.inr ⟨rfl,t⟩⟩⟩

theorem solve : ∃g, R.Rows d g := by
  have test : E1 V {id} (fun i => ∃g, R.Through i g) :=
    E1.exists' M (R.through_delta M (ident.fst id) (.snd _ _)).1
  exact R.assemble M e k0 (fun _ q => q) (fun _ _ _ p _ => p)
    (k0.induction M test.first (fun _ m => R.extend M e k0 m))

end Rule
end R5AdmissibleSemantics
