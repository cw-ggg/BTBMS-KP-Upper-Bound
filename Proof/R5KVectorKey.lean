import KPLevels.OmegaK

/-! Internal finite keys. Each key is a set of ordered pairs in the given KP model. -/
namespace R5KVector
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef GapStudy.Separation
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
    {A I F G : X → U} {a n i j f g h x y : U}

def Vec (V : Relation U) (a n f : U) := Val.Bounded.GraphOn V a f n

def Agree (V : Relation U) (a i f g : U) :=
  ∀ j, Mem V j i → ∀ x, Mem V x a → (Graph.Entry V f j x ↔ Graph.Entry V g j x)

def Earlier (V : Relation U) (a n f g : U) :=
  ∃ i, Mem V i n ∧ Agree V a i f g ∧ ∃ x, Mem V x a ∧ Graph.Entry V f i x ∧
    ∃ y, Mem V y a ∧ Graph.Entry V g i y ∧ Mem V x y

theorem check_Vec (u : Term Γ A) (v : Term Γ I) (w : Term Γ F) :
    Def V Γ (fun z => Vec V (A z) (I z) (F z)) := GapStudy.GapNext.graph_small u w v

theorem check_Agree [Nonempty U] (u : Term Γ A) (v : Term Γ I) (w : Term Γ F) (l : Term Γ G) :
    Def V Γ (fun z => Agree V (A z) (I z) (F z) (G z)) := by unfold Agree; kp_form

theorem check_Earlier [Nonempty U] (u : Term Γ A) (v : Term Γ I) (w : Term Γ F) (l : Term Γ G) :
    Def V Γ (fun z => Earlier V (A z) (I z) (F z) (G z)) := by
  unfold Earlier Agree
  kp_form

theorem vectors [Nonempty U] (C : GapStudy.Separation.Core V) (a : U) (k : Mem V n C.omega) :
    ∃ d, ∀ f, Mem V f d ↔ Vec V a n f := by
  obtain ⟨b,t⟩ := C.valuations a
  obtain ⟨d,p⟩ := C.kp.separate b (check_Vec (.const a) (.const n) ident)
  refine ⟨d,fun f => (p _).trans (and_iff_right_of_imp fun h => (t.1 _).mpr ?_)⟩
  exact ⟨n,fun _ u => C.least.2 _ u _ k,h⟩

theorem Vec.read (p : Vec V a n f) (m : Mem V i n) :
    ∃ x, Mem V x a ∧ Graph.Entry V f i x := by
  obtain ⟨x,t,_⟩ := p.1.2 i m
  exact ⟨x,p.2 _ _ t,t⟩

theorem Agree.symm (p : Agree V a i f g) : Agree V a i g f :=
  fun _ m _ l => (p _ m _ l).symm

theorem Agree.trans (p : Agree V a i f g) (q : Agree V a i g h) : Agree V a i f h :=
  fun _ m _ l => (p _ m _ l).trans (q _ m _ l)

theorem Agree.restrict (p : Agree V a i f g) (q : Head.Trans V i) (m : Mem V j i) :
    Agree V a j f g := fun _ l => p _ (q _ m _ l)

theorem Agree.eq (p : Agree V a n f g) (M : KP V) (s : Vec V a n f) (t : Vec V a n g) :
    f = g := by
  have sub {f g} (q : Agree V a n f g) (u : Vec V a n f) : Sub V f g := by
    intro z m
    obtain ⟨i,x,k,e⟩ := u.1.1 _ m
    have v : Graph.Entry V f i x := ⟨_,m,e⟩
    obtain ⟨w,b,c⟩ := (q _ k _ (u.2 _ _ v)).mp v
    exact (M.facts.pair_eq c).trans (M.facts.pair_eq e).symm ▸ b
  exact M.facts.ext _ _ fun z => ⟨sub p s z,sub p.symm t z⟩

theorem Earlier.irrefl (M : KP V) (s : Vec V a n f) : ¬Earlier V a i f f := by
  rintro ⟨_,_,_,_,_,p,_,_,q,l⟩
  obtain rfl := s.1.single p q
  exact M.no_self _ l

theorem Earlier.trans [Nonempty U] (M : KP V) (o : Head.Ord V a) (r : Head.Ord V n)
    (s : Vec V a n g) (p : Earlier V a n f g) (q : Earlier V a n g h) : Earlier V a n f h := by
  obtain ⟨i,u,b,x,v,e,y,w,c,l⟩ := p
  obtain ⟨j,t,d,z,z0,k,y',w',c',l'⟩ := q
  rcases M.compare (PairLex.member_ord r u) (PairLex.member_ord r t) with m|rfl|m
  · exact ⟨_,u,b.trans (d.restrict (r.2 _ t) m),_,v,e,_,w,(d _ m _ w).mp c,l⟩
  · obtain rfl := s.1.single c k
    exact ⟨_,u,b.trans d,_,v,e,_,w',c',o.2 _ w' _ l' _ l⟩
  exact ⟨_,t,(b.restrict (r.2 _ u) m).trans d,_,z0,(b _ m _ z0).mpr k,_,w',c',l'⟩

theorem compare_vec [Nonempty U] (M : KP V) (o : Head.Ord V a) (r : Head.Ord V n)
    (s : Vec V a n f) (t : Vec V a n g) : Earlier V a n f g ∨ f=g ∨ Earlier V a n g f := by
  by_cases p : Agree V a n f g
  · exact .inr (.inl (p.eq M s t))
  let P := fun i => Mem V i n ∧ ¬∀ x, Mem V x a → (Graph.Entry V f i x ↔ Graph.Entry V g i x)
  have d : Def V {id} P := by unfold P; kp_form
  have bad : ∃ i, P i := by
    by_contra h
    exact p fun i l => of_not_not fun v => h ⟨i,l,v⟩
  obtain ⟨i,⟨m,b⟩,m0⟩ := M.minimal (.small d) bad
  have same : Agree V a i f g := fun j l => of_not_not fun v => m0 _ l ⟨r.1 _ m _ l,v⟩
  obtain ⟨x,u,e⟩ := s.read m
  obtain ⟨y,v,c⟩ := t.read m
  rcases M.compare (PairLex.member_ord o u) (PairLex.member_ord o v) with h|rfl|h
  · exact .inl ⟨_,m,same,_,u,e,_,v,c,h⟩
  · exact (b fun _ _ => ⟨fun q => s.1.single e q ▸ c,fun q => t.1.single c q ▸ e⟩).elim
  exact .inr (.inr ⟨_,m,same.symm,_,v,c,_,u,e,h⟩)

end
end R5KVector
