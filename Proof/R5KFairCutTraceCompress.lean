import R5KFairCutTraceRecord
set_option autoImplicit false
noncomputable section
namespace R5KFairCutTrace
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobilePairs
open R5KFairMobile (Point Pairs Board startBoard om)
open R5KLowerRestart.FairRun (X graph)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairAudit R5KFairSimultaneous R5KFairSelect
open R5KWorlds (rank)
variable {α : Type} {w v u : World} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {i L m k n q : ℕ} {f g : X → X} {x : X} {A : N α} {σ : α → U} {τ : α → Obj}
  {a c : α} {F : Set Formula} {Γ : List (N α)} {s : Site} {r : List Bool}
open R5KFairMobile.Point R5KFairMobilePairs.Raw
open R5KFairEscape (Cap)
variable {η ξ : ℕ → U} {δ : ℕ → Obj} {d : Tree F a c Γ}

def Recode (n : ℕ) (b : Pairs) (x y : U) := Carries b x y ∧ Tiny (n+1) y

theorem bundle (n : ℕ) (l : List U) : ∃ b, Match n b ∧ ∀ x ∈ l, ∃ y, Recode n b x y := by
  obtain ⟨b,h,_,r⟩ := diagonal (σ := init) (n := n+1) (by intro i p m; cases i <;> cases m) []
  obtain ⟨t,_,j,k⟩ := h.many l
  refine ⟨t,j,?_⟩
  intro x e; obtain ⟨y,a,f⟩ := k x e; exact ⟨y,a,f r⟩

theorem FalseAt.transfer {b : Pairs} {σ' : α → U} (a : FalseAt σ Γ)
    (cap : Cap n Γ) (h : Match n b) (j : ∀ i, Recode n b (σ i) (σ' i)) : FalseAt σ' Γ :=
  fun A e => mt (congruent A h (cap _ e) (fun i _ => (j i).1)).mpr (a _ e)

/-- Record *all* eigenobjects on the given branch before mapping any of them. -/
theorem Path.transport (a : Path s η d r σ) (cap : Cap n Γ) (cut : d.cuts ≤ n) :
    ∃ l : List U, ∀ b, Match n b → (∀ x ∈ l, ∃ y, Recode n b x y) →
      ∀ σ', (∀ i, Recode n b (σ i) (σ' i)) → ∃ ξ, Path s ξ d r σ' ∧ ∀ i, Recode n b (η i) (ξ i) := by
  induction d generalizing r
  all_goals try solve | simp [Path] at a
  all_goals rw [Path] at a
  case source =>
    obtain ⟨h,rfl,θ,rfl,rfl⟩ := a
    refine ⟨[],fun b j _ τ t => ⟨τ ∘ θ,?_,fun i => t (θ i)⟩⟩
    rw [Path]; exact ⟨h.transfer cap j t,rfl,θ,rfl,rfl⟩
  case weak sub _ ih =>
    obtain ⟨l,h⟩ := ih a.2 (fun _ m => cap _ (sub m)) cut
    refine ⟨l,fun b j u τ t => ?_⟩
    obtain ⟨ξ,k,e⟩ := h b j u τ t
    exact ⟨ξ,by rw [Path]; exact ⟨a.1.transfer cap j t,k⟩,e⟩
  all_goals try
    rename_i ih jh
    rw [Tree.cuts] at cut
    rcases a.2 with z|z
    · obtain ⟨l,h⟩ := ih z (by
        intro A m; rcases List.mem_cons.mp m with rfl|m
        · first | (have h' := cap _ List.mem_cons_self; rw [N.depth] at h'; omega) | omega
        first | exact cap _ (List.mem_cons_of_mem _ m) | exact cap _ m) (by omega)
      refine ⟨l,fun b j u τ t => ?_⟩
      obtain ⟨ξ,k,e⟩ := h b j u τ t
      exact ⟨ξ,by rw [Path]; exact ⟨a.1.transfer cap j t,.inl k⟩,e⟩
    obtain ⟨l,h⟩ := jh z (by
      intro A m; rcases List.mem_cons.mp m with rfl|m
      · first | (have h' := cap _ List.mem_cons_self; rw [N.depth] at h'; omega) | (rw [N.depth_dual]; omega)
      first | exact cap _ (List.mem_cons_of_mem _ m) | exact cap _ m) (by omega)
    refine ⟨l,fun b j u τ t => ?_⟩
    obtain ⟨ξ,k,e⟩ := h b j u τ t
    exact ⟨ξ,by rw [Path]; exact ⟨a.1.transfer cap j t,.inr k⟩,e⟩
  case all d ih =>
    obtain ⟨y,z⟩ := a.2
    obtain ⟨l,h⟩ := ih z (by
      intro A m; rcases List.mem_cons.mp m with rfl|m
      · have h' := cap _ List.mem_cons_self; rw [N.depth] at h'; omega
      obtain ⟨D,g,rfl⟩ := List.mem_map.mp m
      rw [N.depth_map]; exact cap _ (List.mem_cons_of_mem _ g)) cut
    refine ⟨y::l,fun b j u τ t => ?_⟩
    obtain ⟨y',e⟩ := u y List.mem_cons_self
    obtain ⟨ξ,k,v⟩ := h b j (fun _ m => u _ (List.mem_cons_of_mem _ m)) (R5KLogic.extend τ y')
      (by rintro (_|i); exact e; exact t i)
    exact ⟨ξ,by rw [Path]; exact ⟨a.1.transfer cap j t,y',k⟩,v⟩
  all_goals
    rename_i ih
    obtain ⟨l,h⟩ := ih a.2 (by
      intro A m; rcases List.mem_cons.mp m with rfl|m
      · have h' := cap _ List.mem_cons_self; rw [N.depth] at h'
        first | omega | (rw [N.inst,N.depth_map]; omega)
      exact cap _ (List.mem_cons_of_mem _ m)) cut
    refine ⟨l,fun b j u τ t => ?_⟩
    obtain ⟨ξ,k,e⟩ := h b j u τ t
    exact ⟨ξ,by rw [Path]; exact ⟨a.1.transfer cap j t,k⟩,e⟩

/-- Compose the inverse compression with the board recovered at the moving endpoint. -/
theorem link_back {b : Pairs} (j : Match n b) (a : ∀ i, Recode n b (η i) (ξ i))
    (h : AllLink n u η δ) : AllLink n u ξ δ := by
  classical
  obtain ⟨c,m,r⟩ := h.align
  let t : Pairs := ((b ×ˢ c).filter fun i => i.1.1 = i.2.1).image fun i => (i.1.2,i.2.2)
  have add {p q z : Point} (e : (p,q) ∈ b) (f : (p,z) ∈ c) : (q,z) ∈ t :=
    Finset.mem_image.mpr ⟨((p,q),(p,z)),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨e,f⟩,rfl⟩,rfl⟩
  have data {i} (e : i ∈ t) : ∃ p, (p,i.1) ∈ b ∧ (p,i.2) ∈ c := by
    obtain ⟨⟨⟨p,q⟩,⟨v,z⟩⟩,a,rfl⟩ := Finset.mem_image.mp e
    obtain ⟨a,d⟩ := Finset.mem_filter.mp a
    change p = v at d; subst v; exact ⟨_,Finset.mem_product.mp a⟩
  refine ⟨t,⟨⟨?_,?_⟩,add j.zero m.zero,?_,?_⟩,?_⟩
  · intro i e k l; obtain ⟨_,x,y⟩ := data e
    exact (j.low _ x k l).symm.trans (m.low _ y k l)
  · intro i e k l; obtain ⟨_,x,y⟩ := data e; obtain ⟨_,z,p⟩ := data l
    exact (j.highLt _ x _ z).symm.trans (m.highLt _ y _ p)
  · intro i e; obtain ⟨_,x,_⟩ := data e; exact j.right _ x
  · intro i e; obtain ⟨p,_,y⟩ := data e; exact m.right (p,i.2) y
  intro i
  obtain ⟨f,k,e⟩ := reverse j (a i).1
  obtain ⟨g,l,d⟩ := r i
  refine ⟨g ∘ f,?_,by rw [← d,← e,act_act]⟩
  intro p v
  have m : f p ∈ (η i).val.pts := by rw [← e,pts_act]; exact List.mem_map_of_mem v
  refine add ?_ (l _ m)
  obtain ⟨⟨x,y⟩,w,t⟩ := Finset.mem_image.mp (k _ v)
  change (y,x) = (p,f p) at t; rw [Prod.mk.injEq] at t; rwa [← t.2,← t.1]

variable {e : Tree F false true [goal Q]}

theorem compress (h : Path s η e [] init) (l : AllLink n u η δ)
    (cap : (goal Q).depth ≤ n) (cut : e.cuts ≤ n) :
    ∃ ξ, Path s ξ e [] init ∧ AllLink n u ξ δ ∧ ∀ i, Tiny (n+1) (ξ i) := by
  obtain ⟨t,p⟩ := h.transport (by simpa [Cap] using cap) cut
  obtain ⟨b,a,k⟩ := bundle n t
  obtain ⟨ξ,d,q⟩ := p b a k init (by
    intro i; refine ⟨⟨id,?_,act_eq fun _ _ => rfl⟩,?_⟩ <;> intro p m <;> cases i <;> cases m)
  exact ⟨ξ,d,link_back a q l,fun i => (q i).2⟩

/-- Every visited address admits a replay of precisely controlled length.
The lower bound in nonempty slots prevents identification with the input code. -/
theorem Joint.window (j : Joint o Q i L m w v) (ht : e.height+1 < m) (cut : e.cuts < m)
    {o' : OrderD} {i' L' : ℕ} {a b : World}
    (z : Visit body o' ρ Q i' L' e R5KFairCompile.initial a)
    (h : History body o' ρ Q i' L' b s δ e [] R5KFairCompile.initial a)
    (cap : (goal Q).depth ≤ n) (k : e.cuts ≤ n) :
    ∃ ξ, AllLink n b ξ δ ∧ RecordAt o Q i L v e s ξ ∧
      (∀ t, ∀ p ∈ (ξ t).val.pts, p.val < om ^ ((n+1 : ℕ) : Ordinal)) ∧
      ∀ t, (δ t).2 ≠ [] → ∃ p ∈ (ξ t).val.pts, om ^ (n : Ordinal) ≤ p.val := by
  obtain ⟨η,p,l⟩ := recover_root z h (le_max_left (L'+1) n)
  obtain ⟨ξ,q,r,t⟩ := compress p (l.next (le_max_right ..)) cap k
  refine ⟨ξ,r,j.run ht cut q,fun i _ e => (t i).ordinal e,?_⟩
  intro i m
  by_contra! no
  have tiny : Tiny n (ξ i) := by
    intro p e
    refine Point.ext ?_ ?_
    · rw [high_key]; change p.key = ⟨[]⟩; rw [← (ξ i).property.2 p e]
    rw [(R5KFairMobileUnion.digit_iff n p).mp (no p e)]; simp [first]
  obtain ⟨_,b,u⟩ := r.align
  apply m; rw [← read_names,rigid b (u i) (.inl tiny)]; exact (fixedFiber (ξ i)).property.2
end R5KFairCutTrace
