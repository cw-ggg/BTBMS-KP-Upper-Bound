import R5KVectorOrder

/-! Internal stage induction, ordinal rank and bounded recursion with any query set. -/
namespace R5KVector.Stage
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef GapStudy.Separation
noncomputable section
variable {U : Type} [Nonempty U] {V : ℕ → U → U → Prop} {b n a : U}
    (D : Stage V b n) {P : U → Prop}

theorem least (d : FO V {id} P) (e : ∃ s, Mem V s D.d ∧ P s) :
    ∃ s, Mem V s D.d ∧ P s ∧ ∀ t, Mem V t D.d → Graph.Entry V D.r t s → ¬P t := by
  let Q := fun i f => ∃ s, Mem V s D.d ∧ Graph.Pair V s i f ∧ P s
  let E := fun i => ∃ f, Mem V f D.keys ∧ Q i f
  have test : FO V {id} E := by
    unfold E Q
    apply foSome
    refine (FO.small (by kp_form)).both ?_
    apply foSome
    refine (FO.small (by kp_form)).both ((FO.small (by kp_form)).both ?_)
    exact d.comp (one_map (.snd _ _))
  obtain ⟨s,u,p⟩ := e
  obtain ⟨i,_,f,k,h⟩ := (D.dom _).mp u
  obtain ⟨j,⟨g,l,q⟩,m⟩ := D.C.kp.minimal test ⟨i,f,k,s,u,h,p⟩
  have test' : FO V {id} (Q j) := by
    unfold Q
    apply foSome
    refine (FO.small (by kp_form)).both ((FO.small (by kp_form)).both ?_)
    exact d.comp (one_map (.snd _ _))
  obtain ⟨r,_,⟨t,v,y,w⟩,m'⟩ := least_vec D.C D.len test' ⟨g,(D.key _).mp l,q⟩
  refine ⟨t,v,w,?_⟩
  intro z z0 e z1
  obtain ⟨i',_,f',k',c⟩ := (D.dom _).mp z0
  rcases (D.cmp z0 v c y).mp e with h|⟨rfl,h⟩
  · exact m _ h ⟨_,k',_,z0,c,z1⟩
  exact m' _ ((D.key _).mp k') h ⟨_,z0,c,z1⟩

theorem induction (d : FO V {id} P) (step : ∀ s, Mem V s D.d →
    (∀ t, Mem V t D.d → Graph.Entry V D.r t s → P t) → P s) : ∀ s, Mem V s D.d → P s := by
  intro s u
  by_contra p
  obtain ⟨t,v,q,l⟩ := D.least d.neg ⟨s,u,p⟩
  exact q (step t v fun _ w h => of_not_not (l _ w h))

theorem rank : ∃ o g, Rank V D.d D.r o g := by
  let L := D.linear.order
  have M := D.C.kp
  have total : ∀ s, Mem V s D.d → L.Good s :=
    D.induction (GapStudy.Separation.good L M ident).first
      (fun _ u ih => Chain.close M u (fun _ h => ih _ h.1 h.2.2))
  have seg : L.Segment D.d := ⟨fun _ p => p, fun _ _ _ p => p.1⟩
  obtain ⟨o,f,h,_,t⟩ := Chain.assemble M seg total
  have chart := t (fun _ => True) D.d (fun _ => (and_iff_left trivial).symm)
  obtain ⟨g,c,w⟩ := M.clean D.d o f
  refine ⟨o,g,h,⟨⟨c,?_⟩,?_⟩,?_⟩
  · intro s u
    obtain ⟨i,l,p⟩ := chart.1 _ u trivial
    refine ⟨i,(w _ _).mpr ⟨u,l,p⟩,?_⟩
    intro j q
    obtain ⟨_,m,r⟩ := (w _ _).mp q
    exact (chart.2.2 _ u trivial _ m r _ u trivial _ l p).1.mp rfl
  · intro i
    constructor
    · intro l
      obtain ⟨s,u,_,p⟩ := chart.2.1 _ l
      exact ⟨s,(w _ _).mpr ⟨u,l,p⟩⟩
    exact fun ⟨_,p⟩ => ((w _ _).mp p).2.1
  intro s t i j p q
  obtain ⟨u,l,e⟩ := (w _ _).mp p
  obtain ⟨v,m,r⟩ := (w _ _).mp q
  obtain ⟨x,y⟩ := chart.2.2 _ u trivial _ l e _ v trivial _ m r
  exact ⟨x,⟨fun d => y.mp ⟨u,v,d⟩,fun d => (y.mpr d).2.2⟩⟩

theorem solve (R : Recursor V D.d D.r a) : ∃ g, RecursOn R D.d g := by
  obtain ⟨_,_,w⟩ := D.rank
  exact R.solve D.C.kp D.linear w

theorem unique (R : Recursor V D.d D.r a) {g h : U} (p : RecursOn R D.d g)
    (q : RecursOn R D.d h) : ∀ s, Mem V s D.d → ∀ x, Mem V x a →
      (Graph.Entry V g s x ↔ Graph.Entry V h s x) := by
  obtain ⟨_,_,w⟩ := D.rank
  exact fun _ u _ v => R.unique D.C.kp D.linear w p q u v

end
end R5KVector.Stage
