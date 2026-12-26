import OrdinalBridge.RealLayer

/-! 内部公式的有界性证书。`Well` 负责元数、子式与下标合法性，另用一个
集合封闭于有界式的直接子式。量词须从旧槽取界。 -/
namespace R5AdmissibleModel
open GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth Formula
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {a d t f g n p s x y : U}

def SmallStep (V : Relation U) (s f : U) : Prop :=
  ∃ n p, (Node V f n 0 p ∨ Node V f n 1 p) ∨
    (Node V f n 2 p ∧ Mem V p s) ∨
    (Node V f n 3 p ∧ ∃ x y, Graph.Pair V p x y ∧ Mem V x s ∧ Mem V y s) ∨
    (Node V f n 4 p ∧ ∃ m b x y z j, Check.Succ V n m ∧ Node V p m 3 b ∧
      Graph.Pair V b x y ∧ Node V x m 1 z ∧ Graph.Pair V z n j ∧ Mem V j n ∧ Mem V y s)

def SmallCode (V : Relation U) (f : U) : Prop :=
  ∃ s, Mem V f s ∧ ∀ u, Mem V u s → SmallStep V s u

theorem small_mono (h : SmallStep V s f) (u : Sub V s t) : SmallStep V t f := by
  obtain ⟨n,p,h⟩ := h
  refine ⟨n,p,?_⟩
  rcases h with l|⟨k,m⟩|⟨k,x,y,q,b,c⟩|⟨k,m,b,x,y,z,j,e,v,q,r,o,i,l⟩
  · exact .inl l
  · exact .inr (.inl ⟨k,u _ m⟩)
  · exact .inr (.inr (.inl ⟨k,x,y,q,u _ b,u _ c⟩))
  exact .inr (.inr (.inr ⟨k,m,b,x,y,z,j,e,v,q,r,o,i,u _ l⟩))

theorem small_add [Nonempty U] (M : KP V) (h : ∀ u, Mem V u s → SmallStep V s u)
    (k : SmallStep V s f) : SmallCode V f := by
  obtain ⟨b,e⟩ := M.adjoin s f
  have u : Sub V s b := fun _ m => (e _).mpr (.inl m)
  refine ⟨b,(e _).mpr (.inr rfl),fun x m => small_mono ?_ u⟩
  rcases (e _).mp m with l|rfl
  · exact h _ l
  exact k

theorem compile_small [Nonempty U] (H : Core V) (r : RowTest V a d t)
    {q : Formula} (h : Matrix true q) : ∀ n, FiniteOrd V n → ∀ σ : ℕ → U,
    (∀ i, Mem V (σ i) n) → ∃ f, SmallCode V f ∧ Interprets V a d t n q σ f := by
  induction h with
  | eq i j =>
    intro n l σ m
    obtain ⟨p,e⟩ := kp_pair H (σ i) (σ j)
    obtain ⟨f,k⟩ := kp_node_exists H n 0 p
    have w := kp_well_atom H l (.inl k) e (m i) (m j)
    obtain ⟨b,_,z⟩ := H.least.1.1
    refine ⟨f,small_add H.kp (s:=b) (fun u v => (z u v).elim)
      ⟨n,p,.inl (.inl k)⟩,w,fun v b g ρ a0 => ?_⟩
    rw [r.2.2 _ _ _ ⟨b,g,w⟩,kp_eval_iff H k]
    exact (atom_iff false e g (a0 i) (a0 j)).trans Subtype.val_inj
  | mem i j =>
    intro n l σ m
    obtain ⟨p,e⟩ := kp_pair H (σ i) (σ j)
    obtain ⟨f,k⟩ := kp_node_exists H n 1 p
    have w := kp_well_atom H l (.inr k) e (m i) (m j)
    obtain ⟨b,_,z⟩ := H.least.1.1
    refine ⟨f,small_add H.kp (s:=b) (fun u v => (z u v).elim)
      ⟨n,p,.inl (.inr k)⟩,w,fun v b g ρ a0 => ?_⟩
    rw [r.2.2 _ _ _ ⟨b,g,w⟩,kp_eval_iff H k]
    exact atom_iff true e g (a0 i) (a0 j)
  | neg _ ih =>
    intro n l σ m
    obtain ⟨p,⟨s,e,u⟩,w,b⟩ := ih n l σ m
    obtain ⟨f,k⟩ := kp_node_exists H n 2 p
    have v := kp_well_not H l k w
    refine ⟨f,small_add H.kp u ⟨n,p,.inr (.inl ⟨k,e⟩)⟩,v,fun x y g ρ z => ?_⟩
    rw [r.2.2 _ _ _ ⟨y,g,v⟩,kp_eval_iff H k]
    exact not_congr (b x y g ρ z)
  | both _ _ ih jh =>
    intro n l σ m
    obtain ⟨x,⟨s,e,u⟩,w,b⟩ := ih n l σ m
    obtain ⟨y,⟨s',e',u'⟩,w',b'⟩ := jh n l σ m
    obtain ⟨z,j⟩ := H.kp.merge s s'
    obtain ⟨p,o⟩ := kp_pair H x y
    obtain ⟨f,k⟩ := kp_node_exists H n 3 p
    have v := kp_well_and H l k o w w'
    have all (i) (m : Mem V i z) : SmallStep V z i := by
      rcases (j _).mp m with h|h
      · exact small_mono (u _ h) (fun _ a => (j _).mpr (.inl a))
      exact small_mono (u' _ h) (fun _ a => (j _).mpr (.inr a))
    refine ⟨f,small_add H.kp all ⟨n,p,.inr (.inr (.inl
      ⟨k,x,y,o,(j _).mpr (.inl e),(j _).mpr (.inr e')⟩))⟩,v,fun i h g ρ a0 => ?_⟩
    rw [r.2.2 _ _ _ ⟨h,g,v⟩,kp_eval_iff H k]
    exact (conj_iff o).trans (and_congr (b i h g ρ a0) (b' i h g ρ a0))
  | exists' _ e => cases e
  | @bd q i j ne _ ih =>
    intro n l σ m
    obtain ⟨w,c,e⟩ := kp_finite_succ H l
    have slot (k) : Mem V (update σ i n k) w := by
      apply (c _).mpr
      by_cases h : k=i
      · subst k; simp
      rw [update_of_ne h]
      exact .inl (m _)
    obtain ⟨y,⟨s,sy,u⟩,wy,ey⟩ := ih w e _ slot
    obtain ⟨z,hz⟩ := kp_pair H n (σ j)
    obtain ⟨x,hx⟩ := kp_node_exists H w 1 z
    have wx := kp_well_atom H e (.inr hx) hz ((c _).mpr (.inr rfl)) ((c _).mpr (.inl (m j)))
    obtain ⟨b,hb⟩ := kp_pair H x y
    obtain ⟨p,hp⟩ := kp_node_exists H w 3 b
    have wp := kp_well_and H e hp hb wx wy
    obtain ⟨f,hf⟩ := kp_node_exists H n 4 p
    have wf := kp_well_ex H l hf c wp
    refine ⟨f,small_add H.kp u ⟨n,p,.inr (.inr (.inr
      ⟨hf,w,b,x,y,z,σ j,c,hp,hb,hx,hz,m j,sy⟩))⟩,wf,fun v h g ρ a0 => ?_⟩
    rw [r.2.2 _ _ _ ⟨h,g,wf⟩,kp_eval_iff H hf]
    have body (X : Inside V a) (b') (k : Mem V b' d) (step : Val.Append V v X.val b') :
        Graph.Entry V t p b' ↔ EdgeCode.Sat (inner V a) ((bel i j).and q) (update ρ i X) := by
      have g' := kp_push_length H r k g c step
      have fit := a0.kp_next H i X g step
      rw [r.2.2 _ _ _ ⟨k,g',wp⟩,kp_eval_iff H hp,At,conj_iff hb,
        r.2.2 _ _ _ ⟨k,g',wx⟩,kp_eval_iff H hx]
      have left := fit i
      have right := fit j
      rw [update_self] at left
      rw [update_of_ne ne.symm] at right
      exact and_congr (atom_iff true hz g' left right) (ey b' k g' _ fit)
    constructor
    · rintro ⟨X,b',u,k,step,v'⟩
      exact ⟨⟨X,u⟩,(body ⟨X,u⟩ _ k step).mp v'⟩
    rintro ⟨X,w'⟩
    obtain ⟨b',k,step⟩ := r.1.2.2 _ h _ X.property
    exact ⟨X.val,b',X.property,k,step,(body X _ k step).mpr w'⟩
end
end R5AdmissibleModel
