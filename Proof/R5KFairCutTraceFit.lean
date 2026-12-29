import R5KFairCutTraceReplay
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
open R5KFairMobile (Fit)

/-- Strengthen `R5KFairMobilePairs.batch` by retaining the exact high part. -/
theorem batch_high {s : Pairs} (h : Fit (n+1) s) (z : (first,first) ∈ s) (l : List Point) :
    ∃ f : Point → Point, (∀ x, ∃ i ∈ s, high (n+1) (f x) = high (n+1) i.2) ∧
      Fit n (s ∪ (l.map fun x => (x,f x)).toFinset) := by
  classical
  let H := high (n+1)
  let T := (l.map (high n)).toFinset ∪ s.image (high n ∘ Prod.fst)
  let D := T.sup Point.digit + 1
  let r (x : Point) := (T.filter (· < x)).card
  have rm {x y : Point} (a : x ∈ T) (b : x < y) : r x < r y := by
    apply Finset.card_lt_card; refine ⟨fun i m => ?_,fun m => ?_⟩
    · obtain ⟨e,t⟩ := Finset.mem_filter.mp m; exact Finset.mem_filter.mpr ⟨e,t.trans b⟩
    exact lt_irrefl _ (Finset.mem_filter.mp (m (Finset.mem_filter.mpr ⟨a,b⟩))).2
  have prev (x : Point) : ∃ a ∈ s, H a.1 ≤ x.pop ∧ ∀ i ∈ s, H i.1 ≤ x.pop → H i.1 ≤ H a.1 := by
    let u := s.filter fun i => H i.1 ≤ x.pop
    have ne : u.Nonempty := ⟨_,Finset.mem_filter.mpr ⟨z,by simp [H,first_le]⟩⟩
    obtain ⟨a,m,d⟩ := Finset.exists_max_image u (fun i => H i.1) ne
    exact ⟨a,(Finset.mem_filter.mp m).1,(Finset.mem_filter.mp m).2,
      fun _ i j => d _ (Finset.mem_filter.mpr ⟨i,j⟩)⟩
  choose a mem lo hi using prev
  let d (x : Point) := if H (a x).1 = x.pop then x.digit else D + r x
  let u (x : Point) := (H (a x).2).push (d x)
  have sm {x y : Point} (m : x ∈ T) (b : x < y) : u x < u y := by
    have split : x.pop < y.pop ∨ x.pop = y.pop ∧ x.digit < y.digit := by
      rw [← push_lt,push_pop,push_pop]; exact b
    have le := split.elim le_of_lt fun j => j.1.le
    refine push_lt.mpr ?_
    rcases (hi y _ (mem x) ((lo x).trans le)).lt_or_eq with e|e
    · exact .inl ((h.highLt _ (mem x) _ (mem y)).mp e)
    refine .inr ⟨(h.highEq (mem x) (mem y)).mp e,?_⟩
    unfold d; rw [← e]
    split_ifs with i j j
    · exact (split.resolve_left (by rw [← i,← j]; simp)).2
    · exact (show x.digit < D from Nat.lt_succ_of_le (Finset.le_sup (f := Point.digit) m)).trans_le (Nat.le_add_right ..)
    · exact (i (le_antisymm (lo x) (le.trans_eq j.symm))).elim
    exact Nat.add_lt_add_left (rm m b) _
  have iso {x y} (m : x ∈ T) (k : y ∈ T) : x < y ↔ u x < u y := by
    refine ⟨sm m,fun b => ?_⟩
    by_contra! e; rcases e.lt_or_eq with j|rfl
    · exact b.not_gt (sm k j)
    exact lt_irrefl _ b
  have old (i) (m : i ∈ s) : u (high n i.1) = high n i.2 := by
    let x := high n i.1
    have j : H i.1 = x.pop := high_succ ..
    have e : H (a x).1 = H i.1 := le_antisymm ((lo x).trans_eq j.symm) (hi x i m j.le)
    change (H (a x).2).push (d x) = _
    have t : H (a x).2 = H i.2 := (h.highEq (mem _) m).mp e
    have g : x.digit = (high n i.2).digit := h.low _ m _ (Nat.lt_succ_self _)
    rw [t,show d x = x.digit from if_pos (e.trans j),g]; unfold H; rw [high_succ,push_pop]
  choose f eq low using fun x => paste x (u (high n x)) n
  let S := s ∪ (l.map fun x => (x,f x)).toFinset
  have align (i) (m : i ∈ S) : high n i.1 ∈ T ∧ u (high n i.1) = high n i.2 ∧
      ∀ j < n, (high j i.1).digit = (high j i.2).digit := by
    rcases Finset.mem_union.mp m with m|m
    · exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem (high n ∘ Prod.fst) m),old _ m,h.down.low _ m⟩
    obtain ⟨x,k,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
    exact ⟨Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem k)),(eq x).symm,low x⟩
  refine ⟨f,fun x => ⟨_,mem (high n x),?_⟩,fun i m => (align i m).2.2,fun i m j k => ?_⟩
  · rw [high_succ,eq]; unfold u; rw [pop_push]
  rw [← (align i m).2.1,← (align j k).2.1]; exact iso (align i m).1 (align j k).1

structure Match (n : ℕ) (b : Pairs) : Prop extends Fit n b where
  zero : (first,first) ∈ b
  left : ∀ i ∈ b, i.1.key.names = []
  right : ∀ i ∈ b, i.2.key.names = []

abbrev Carries (b : Pairs) (x y : U) := Aligns b x y.val

def Tiny (n : ℕ) (x : U) := ∀ p ∈ x.val.pts, high n p = first

variable {b : Pairs} {y z : U}

theorem Match.symm (h : Match n b) : Match n (b.image Prod.swap) := by
  refine ⟨h.toFit.back,Finset.mem_image_of_mem Prod.swap h.zero,?_,?_⟩
  · intro i m; obtain ⟨j,l,rfl⟩ := Finset.mem_image.mp m; exact h.right _ l
  intro i m; obtain ⟨j,l,rfl⟩ := Finset.mem_image.mp m; exact h.left _ l

theorem reverse (h : Match n b) (t : Carries b y z) : Carries (b.image Prod.swap) z y := by
  obtain ⟨g,_,d⟩ := isoPt h.toFit.back
  obtain ⟨f,k,e⟩ := t
  have fg p (m : p ∈ y.val.pts) : (f p,p) ∈ b.image Prod.swap := Finset.mem_image_of_mem Prod.swap (k _ m)
  refine ⟨g,?_,?_⟩
  · intro p m; rw [← e,pts_act] at m; obtain ⟨p,j,rfl⟩ := List.mem_map.mp m
    rw [d _ _ (fg p j)]; exact fg p j
  rw [← e,act_act]; exact act_eq fun p j => d _ _ (fg p j)

theorem Match.atomic {u v : U} (h : Match n b) (t : Carries b y z) (k : Carries b u v) :
    (y = u ↔ z = v) ∧ (Mem V y u ↔ Mem V z v) := by
  obtain ⟨g,m,r⟩ := isoPt h.toFit
  have val {x y : U} (a : Carries b x y) : onPts (src b) x.val ∧ act g x.val = y.val := by
    obtain ⟨_,q,d⟩ := a
    exact ⟨fun _ e => ⟨_,q _ e⟩,(act_ext (fun _ e => r _ _ (q _ e))).trans d⟩
  obtain ⟨i,e⟩ := val t; obtain ⟨j,d⟩ := val k
  change (_ ↔ _) ∧ (rel y.val u.val ↔ rel z.val v.val)
  rw [Subtype.ext_iff,Subtype.ext_iff (a1 := z),← e,← d,eq_act m i j,rel_act m i j]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem Match.many (h : Match (n+1) b) (l : List U) :
    ∃ t, b ⊆ t ∧ Match n t ∧ ∀ x ∈ l, ∃ y, Carries t x y ∧
      ((∀ i ∈ b, high (n+1) i.2 = first) → Tiny (n+1) y) := by
  let pts := l.flatMap fun x => x.val.pts
  obtain ⟨g,k,d⟩ := batch_high h.toFit h.zero pts
  let t := b ∪ (pts.map fun p => (p,g p)).toFinset
  have sub : b ⊆ t := Finset.subset_union_left
  have add {p} (e : p ∈ pts) : (p,g p) ∈ t := Finset.mem_union_right _
    (List.mem_toFinset.mpr (List.mem_map_of_mem (f := fun p => (p,g p)) e))
  have j : Match n t := by
    refine ⟨d,sub h.zero,?_,?_⟩
    · intro i e; rcases Finset.mem_union.mp e with e|e; exact h.left _ e
      obtain ⟨p,l,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp e)
      obtain ⟨x,_,m⟩ := List.mem_flatMap.mp l; exact x.property.2 _ m
    intro i e; rcases Finset.mem_union.mp e with e|e; exact h.right _ e
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp e)
    obtain ⟨a,u,r⟩ := k p
    change (g p).key.names = []
    rw [← high_key (g p) (n+1),r,high_key]; exact h.right _ u
  obtain ⟨f,m,l⟩ := isoPt j.toFit
  refine ⟨t,sub,j,?_⟩
  intro x e
  have item {p} (m : p ∈ x.val.pts) := add (List.mem_flatMap.mpr ⟨x,e,m⟩)
  have a : onPts (src t) x.val := fun _ e => ⟨_,item e⟩
  have eq : act f x.val = act g x.val := act_ext fun p r => l _ _ (item r)
  have ok : Raw.ok (act g x.val) := by
    refine ⟨eq ▸ valid_act m a x.property.1,?_⟩
    intro p r; rw [pts_act] at r; obtain ⟨p,hr,rfl⟩ := List.mem_map.mp r; exact j.right _ (item hr)
  refine ⟨⟨_,ok⟩,⟨g,fun _ e => item e,rfl⟩,?_⟩
  intro low p e; change p ∈ (act g x.val).pts at e
  rw [pts_act] at e; obtain ⟨p,_,rfl⟩ := List.mem_map.mp e
  obtain ⟨i,m,r⟩ := k p; exact r.trans (low i m)

theorem Match.extend (h : Match (n+1) b) (x : U) : ∃ t y, b ⊆ t ∧ Match n t ∧ Carries t x y ∧
    ((∀ i ∈ b, high (n+1) i.2 = first) → Tiny (n+1) y) := by
  obtain ⟨t,s,j,k⟩ := h.many [x]
  obtain ⟨y,a,l⟩ := k x List.mem_cons_self
  exact ⟨t,y,s,j,a,l⟩
end R5KFairCutTrace
