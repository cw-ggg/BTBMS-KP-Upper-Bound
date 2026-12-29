import R5KPointsFinite
namespace R5KPoints
open GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
    {f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : X → U}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z : U}
open R5KVector
variable [Nonempty U] {H : Core V}

/-- 有界性质在任意内部有限长度上倒推。 -/
theorem reverse_nat {P : U → Prop} (num : Mem V k H.omega) (test : Def V {id} P)
    (u : P k) (step : ∀i, Mem V i k → ∀j, Check.Succ V i j → P j → P i)
    (empty : Zero V x) : P x := by
  have z : Def V {id} (fun i => Upto V k i → P i → P x) :=
    (by kp_form : Def V {id} (fun i => Upto V k i)).imp
      (test.imp (test.comp (fun _ => x) (one_map (.const _))))
  refine H.kp.nat_induct H.least (.small z) ?_ ?_ k num (.inr rfl) u
  · intro i e _ m
    have h := H.ext i x fun y => iff_of_false (e y) (empty y)
    exact h ▸ m
  intro i _ ih j s p q
  have l := p.sub (PairLex.member_ord H.ord num) ((s _).mpr (.inr rfl))
  exact ih (.inl l) (step i l j s q)

namespace Pool
variable (A : Pool H c d)
include A

theorem collect_vec (num : Mem V k H.omega) (nn : Mem V n H.omega)
    (dom : ∀t, Mem V t b → Vec V n k t) {R : U → U → Prop}
    (test : Def V (up {id} id) (fun z : U × U => R z.1 z.2))
    (base : ∀ t, Mem V t b → Coded V c d (R t)) :
    Coded V c d (fun z => ∃ t, Mem V t b ∧ R t z) := by
  obtain ⟨r,u⟩ := H.kp.relation b c (R:=R) (.bounded test)
  let B := fun i f z => ∃t, Mem V t b ∧ Agree V n i f t ∧ Graph.Entry V r t z
  let P := fun i => ∀f, Mem V f b → Coded V c d (B i f)
  have p : Def V {id} P := by unfold P Coded B Agree; kp_form
  have top : P k := by
    intro f m
    refine (base f m).congr ?_
    intro z l
    constructor
    · exact fun e => ⟨f,m,fun _ _ _ _ => Iff.rfl,(u _ _).mpr ⟨m,l,e⟩⟩
    rintro ⟨t,v,h,j⟩
    obtain rfl := h.eq H.kp (dom _ m) (dom _ v)
    exact ((u _ _).mp j).2.2
  have step : ∀i, Mem V i k → ∀j, Check.Succ V i j → P j → P i := by
    intro i m j s ih f fm
    let T := fun x z => ∃t, Mem V t b ∧ Agree V n i f t ∧ Graph.Entry V t i x ∧ Graph.Entry V r t z
    have d0 : Def V (up {id} id) (fun z : U × U => T z.1 z.2) := by unfold T Agree; kp_form
    have piece (x) (_ : Mem V x n) : Coded V c d (T x) := by
      by_cases e : ∃t, Mem V t b ∧ Agree V n i f t ∧ Graph.Entry V t i x
      · obtain ⟨t,tm,a,w⟩ := e
        refine (ih _ tm).congr ?_
        intro z _
        constructor
        · rintro ⟨v,vm,q,l⟩
          exact ⟨v,vm,a.trans (fun y h => q _ ((s y).mpr (.inl h))),
            (q _ ((s _).mpr (.inr rfl)) _ ((dom _ tm).2 _ _ w)).mp w,l⟩
        rintro ⟨v,vm,q,kx,l⟩
        refine ⟨v,vm,?_,l⟩
        intro y h z _
        rcases (s _).mp h with h|rfl
        · exact (a.symm.trans q) _ h _ (by assumption)
        exact ⟨fun b => (dom _ tm).1.single w b ▸ kx,fun b => (dom _ vm).1.single kx b ▸ w⟩
      exact A.none (fun _ ⟨_,v,q,h,_⟩ => e ⟨_,v,q,h⟩)
    refine (A.collect_nat nn d0 piece).congr ?_
    intro z _
    constructor
    · exact fun ⟨_,_,_,v,q,_,h⟩ => ⟨_,v,q,h⟩
    rintro ⟨t,v,q,h⟩
    obtain ⟨x,l,g⟩ := (dom _ v).read m
    exact ⟨x,l,t,v,q,g,h⟩
  obtain ⟨x,_,zero⟩ := H.least.1.1
  by_cases e : ∃t, Mem V t b
  · obtain ⟨t,m⟩ := e
    refine (reverse_nat num p top step zero t m).congr ?_
    intro z l
    exact ⟨fun ⟨_,v,_,h⟩ => ⟨_,v,((u _ _).mp h).2.2⟩,
      fun ⟨_,v,h⟩ => ⟨_,v,fun _ a => (zero _ a).elim,(u _ _).mpr ⟨v,l,h⟩⟩⟩
  exact A.none (fun _ ⟨_,v,_⟩ => e ⟨_,v⟩)

end Pool
end
end R5KPoints
