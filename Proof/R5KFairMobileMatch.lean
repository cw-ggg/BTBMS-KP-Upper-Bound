import R5KFairMobilePoint
set_option autoImplicit false
noncomputable section
namespace R5KFairMobile
open Function Point

abbrev Pairs := Finset (Point × Point)
structure Fit (n : ℕ) (s : Pairs) : Prop where
  low : ∀ i ∈ s, ∀ j < n, (high j i.1).digit = (high j i.2).digit
  highLt : ∀ i ∈ s, ∀ j ∈ s, high n i.1 < high n j.1 ↔ high n i.2 < high n j.2

variable {s : Pairs} {n m : ℕ} {a b : Point × Point}
namespace Fit

theorem highEq (h : Fit n s) (i : a ∈ s) (j : b ∈ s) :
    high n a.1 = high n b.1 ↔ high n a.2 = high n b.2 := by
  simp only [le_antisymm_iff,← not_lt,h.highLt _ j _ i,h.highLt _ i _ j]

theorem down (h : Fit (n+1) s) : Fit n s := by
  refine ⟨fun i m j l => h.low i m j (Nat.lt_succ_of_lt l),?_⟩
  intro i a j b
  rw [split_lt n,split_lt n,h.highLt i a j b,h.highEq a b,h.low _ a n (Nat.lt_succ_self _),
    h.low _ b n (Nat.lt_succ_self _)]

theorem weaken (h : Fit n s) (l : m ≤ n) : Fit m s := by
  induction l with
  | refl => exact h
  | step _ ih => exact ih h.down

theorem back (h : Fit n s) : Fit n (s.image Prod.swap) := by
  constructor
  · intro i e j l; obtain ⟨u,b,rfl⟩ := Finset.mem_image.mp e; exact (h.low _ b _ l).symm
  intro i e j t; obtain ⟨u,b,rfl⟩ := Finset.mem_image.mp e; obtain ⟨v,a,rfl⟩ := Finset.mem_image.mp t
  exact (h.highLt _ b _ a).symm

set_option maxHeartbeats 600000 in
theorem another (h : Fit (n+1) s) (z : (first,first) ∈ s) (x : Point) :
    ∃ u, (∃ i ∈ s, u.key = i.2.key) ∧ ∀ i ∈ s,
      (high n i.1 < high n x ↔ high n i.2 < u) ∧ (high n x < high n i.1 ↔ u < high n i.2) := by
  classical
  by_cases hx : ∃ i ∈ s, high (n+1) i.1 = high (n+1) x
  · obtain ⟨a,r,e⟩ := hx
    refine ⟨(high (n+1) a.2).push (high n x).digit,⟨a,r,high_key ..⟩,fun i m => ?_⟩
    simp only [split_lt n i.1 x,split_lt n x i.1,← e,h.highLt i m a r,h.highLt a r i m,
      h.highEq m r,h.highEq r m,h.low _ m n (Nat.lt_succ_self _)]
    constructor
    · rw [← push_lt,high_succ n i.2,push_pop]
    rw [← push_lt,high_succ n i.2,push_pop]
  have no (i) (m : i ∈ s) : high (n+1) i.1 ≠ high (n+1) x := fun j => hx ⟨i,m,j⟩
  let T := s.filter fun i => high (n+1) i.1 < high (n+1) x
  have ne : T.Nonempty := by
    refine ⟨_,Finset.mem_filter.mpr ⟨z,lt_of_le_of_ne ?_ (no _ z)⟩⟩
    simp only [high_first]; exact first_le _
  obtain ⟨a,ha,top⟩ := Finset.exists_max_image T (fun i => high (n+1) i.1) ne
  obtain ⟨r,ax⟩ := Finset.mem_filter.mp ha
  let d := s.sup (fun i => (high n i.2).digit) + 1
  let u := (high (n+1) a.2).push d
  refine ⟨u,⟨a,r,high_key ..⟩,fun i m => ?_⟩
  rcases lt_or_gt_of_ne (no i m) with b|b
  · have left := (split_lt n i.1 x).mpr (.inl b)
    have right : high n i.2 < u := by
      have le : high (n+1) i.2 ≤ high (n+1) a.2 := by
        rw [← not_lt,← h.highLt _ r _ m]; exact not_lt_of_ge (top _ (Finset.mem_filter.mpr ⟨m,b⟩))
      have j : (high n i.2).digit < d := Nat.lt_succ_of_le (Finset.le_sup (f := fun i : Point × Point => (high n i.2).digit) m)
      have t : (high (n+1) i.2).push (high n i.2).digit < u := push_lt.mpr
        (le.lt_or_eq.imp_right fun e => ⟨e,j⟩)
      rwa [high_succ,push_pop] at t
    exact ⟨iff_of_true left right,iff_of_false left.not_gt right.not_gt⟩
  have left := (split_lt n x i.1).mpr (.inl b)
  have right : u < high n i.2 := by
    have t : u < (high (n+1) i.2).push (high n i.2).digit := push_lt.mpr
      (.inl ((h.highLt _ r _ m).mp (ax.trans b)))
    rwa [high_succ,push_pop] at t
  exact ⟨iff_of_false left.not_gt right.not_gt,iff_of_true left right⟩

theorem more (h : Fit (n+1) s) (z : (first,first) ∈ s) (x : Point) :
    ∃ y, (∃ i ∈ s, y.key = i.2.key) ∧ Fit n (insert (x,y) s) := by
  obtain ⟨u,⟨i,m,e⟩,t⟩ := h.another z x
  obtain ⟨y,d,f⟩ := paste x u n
  refine ⟨y,⟨i,m,by rw [← high_key y n,d,e]⟩,?_,?_⟩
  · intro a r; rcases Finset.mem_insert.mp r with rfl|r
    · exact f
    exact h.down.low _ r
  intro a r b l
  rcases Finset.mem_insert.mp r with rfl|r <;> rcases Finset.mem_insert.mp l with rfl|l
  · simp
  · change high n x < high n b.1 ↔ high n y < high n b.2; rw [d]; exact (t _ l).2
  · change high n a.1 < high n x ↔ high n a.2 < high n y; rw [d]; exact (t _ r).1
  exact h.down.highLt _ r _ l
end Fit
end R5KFairMobile
