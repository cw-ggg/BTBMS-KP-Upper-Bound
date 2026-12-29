import R5KFairMobileTree
set_option autoImplicit false
noncomputable section
namespace R5KFairMobilePairs
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobile Point
open R5KLowerRestart.FairRun (X)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
variable {s : Pairs} {n : ℕ}

theorem batch (h : Fit (n+1) s) (z : (first,first) ∈ s) (l : List Point) :
    ∃ f : Point → Point, (∀ x, ∃ i ∈ s, (f x).key = i.2.key) ∧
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
  · rw [← high_key (f x) n,eq]; exact high_key ..
  rw [← (align i m).2.1,← (align j k).2.1]; exact iso (align i m).1 (align j k).1
end R5KFairMobilePairs
