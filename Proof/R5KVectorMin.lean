import R5KVectorKey

/-! Minimize successively longer prefixes of full witnesses. The quantifier over
witnesses may be unbounded, so it also handles failure of a rank certificate. -/
namespace R5KVector
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef GapStudy.Separation
noncomputable section
variable {U : Type} [Nonempty U] {V : ℕ → U → U → Prop} {P : U → Prop}
    {a n i j f g h : U}

def Best (V : Relation U) (a : U) (P : U → Prop) (i : U) :=
  ∃ f, P f ∧ ∀ g, P g → ¬Earlier V a i g f

theorem best_fo (d : FO V {id} P) (a : U) : FO V {id} (Best V a P) := by
  unfold Best
  apply foSome
  refine (d.comp (one_map (.snd _ _))).both ?_
  apply foAll
  refine (d.comp (one_map (.snd _ _))).imp (FO.neg (FO.small ?_))
  apply check_Earlier <;> kp_form

theorem best_step (M : KP V) (d : FO V {id} P) (u : ∀ f, P f → Vec V a n f)
    (m : Mem V i n) (r : Head.Ord V i) (s : Check.Succ V i j)
    (e : Best V a P i) : Best V a P j := by
  obtain ⟨f,p,t⟩ := e
  let Q := fun x => ∃ g, P g ∧ Agree V a i g f ∧ Graph.Entry V g i x
  have test : FO V {id} Q := by
    unfold Q
    apply foSome
    refine (d.comp (one_map (.snd _ _))).both (FO.small ?_)
    exact (check_Agree (.const _) (.const _) (.snd _ _) (.const _)).and
      (Def.entry (.snd _ _) (.const _) (ident.fst id))
  obtain ⟨x,_,k⟩ := (u _ p).read m
  obtain ⟨y,⟨g,q,b,w⟩,least⟩ := M.minimal test ⟨x,f,p,fun _ _ _ _ => Iff.rfl,k⟩
  refine ⟨g,q,?_⟩
  rintro h l ⟨z,v,c,e,e0,e1,y',y0,y1,e2⟩
  rcases (s z).mp v with v|rfl
  · exact t _ l ⟨z,v,c.trans (b.restrict r.1 v),_,e0,e1,_,y0,(b _ v _ y0).mp y1,e2⟩
  obtain rfl := (u _ q).1.single w y1
  exact least _ e2 ⟨_,l,c.trans b,e1⟩

theorem best_full (C : GapStudy.Separation.Core V) (k : Mem V n C.omega)
    (d : FO V {id} P) (u : ∀ f, P f → Vec V a n f) (p : ∃ f, P f) : Best V a P n := by
  have r := PairLex.member_ord C.ord k
  have test : FO V {id} (fun i => Upto V n i → Best V a P i) :=
    (FO.small (by kp_form)).imp (best_fo d a)
  refine C.kp.nat_induct C.least test ?_ ?_ n k (.inr rfl)
  · intro i e _
    obtain ⟨f,t⟩ := p
    exact ⟨f,t,fun _ _ ⟨_,m,_⟩ => e _ m⟩
  intro i l ih j s jn
  have m := jn.sub r ((s i).mpr (.inr rfl))
  exact best_step C.kp d u m (PairLex.member_ord C.ord l) s (ih (.inl m))

theorem least_vec (C : GapStudy.Separation.Core V) (k : Mem V n C.omega)
    (d : FO V {id} P) (p : ∃ f, Vec V a n f ∧ P f) :
    ∃ f, Vec V a n f ∧ P f ∧ ∀ g, Vec V a n g → Earlier V a n g f → ¬ P g := by
  have test : FO V {id} (fun f => Vec V a n f ∧ P f) :=
    (FO.small (check_Vec (.const _) (.const _) ident)).both d
  obtain ⟨f,⟨u,q⟩,t⟩ := best_full C k test (fun _ h => h.1) p
  exact ⟨f,u,q,fun g v l b => t g ⟨v,b⟩ l⟩

theorem vec_induction (C : GapStudy.Separation.Core V) (k : Mem V n C.omega)
    (d : FO V {id} P) (step : ∀ f, Vec V a n f →
      (∀ g, Vec V a n g → Earlier V a n g f → P g) → P f) :
    ∀ f, Vec V a n f → P f := by
  intro f u
  by_contra p
  obtain ⟨g,v,q,t⟩ := least_vec C k d.neg ⟨f,u,p⟩
  exact q (step g v fun _ w l => of_not_not (t _ w l))

end
end R5KVector
