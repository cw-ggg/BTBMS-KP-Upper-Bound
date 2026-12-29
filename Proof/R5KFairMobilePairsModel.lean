import R5KFairMobilePairsRaw
set_option autoImplicit false
noncomputable section
namespace R5KFairMobilePairs
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobile Point
open R5KLowerRestart.FairRun (X)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
namespace Raw

def fixed (x : Raw) := ∀ p ∈ x.pts, p.key.names = []
def ok (x : Raw) := Valid x ∧ fixed x
variable {x y z : Raw} {a : Head}
theorem base_ok (n : ℕ) : ok (pure n) := ⟨leaf_ok _,by intro _ h; cases h⟩
theorem ok.kid (h : ok x) (m : y ∈ x.kids) : ok y :=
  ⟨(h.1.data _ m).1,fun _ i => h.2 _ (kid_sub m i)⟩
theorem ok.hd (h : ok x) : ok (leaf x.head) := ⟨leaf_ok _,fun _ i => h.2 _ (head_sub _ i)⟩

theorem make (h : ok (leaf a)) (l : List Raw) (d : ∀ x ∈ l, ok x ∧ x.pts ≠ []) :
    ∃ z, ok z ∧ ∀ t, rel t z ↔ within a t ∨ t ∈ l := by
  classical
  let s := l.toFinset.filter (extra a)
  let r := s.sort (· ≤ ·)
  have e (x) : x ∈ r ↔ x ∈ l ∧ extra a x := by simp [r,s]
  refine ⟨pack a r,⟨.build _ _ (List.sortedLT_iff_pairwise.mp s.sortedLT_sort)
    (fun _ m => (d _ ((e _).mp m).1).1.1) (fun _ m => ((e _).mp m).2),?_⟩,?_⟩
  · intro p i; rw [pts_pack] at i; rcases List.mem_append.mp i with j|j
    · obtain ⟨u,m,b⟩ := List.mem_flatMap.mp j; exact (d _ ((e _).mp m).1).1.2 _ b
    exact h.2 _ j
  intro t; rw [rel,head_pack,kids_pack,e]
  by_cases b : within a t
  · simp [b]
  simp only [b,false_or,extra,not_false_eq_true,and_true]; exact and_iff_left_of_imp fun m => (d _ m).2

theorem binary (i j : ℕ) : ∃ k, ∀ n, Mem R5KFairOrdinal.V n k ↔
    Mem R5KFairOrdinal.V n i ∨ Mem R5KFairOrdinal.V n j := by
  obtain ⟨d,h⟩ := R5KFairOrdinal.pair i j
  obtain ⟨k,r⟩ := R5KFairOrdinal.union_set d
  refine ⟨k,fun n => ?_⟩; unfold Graph.Double at h; simp only [r,h]; grind
theorem merge_head (a b : Head) (i : ok (leaf a)) (j : ok (leaf b)) :
    ∃ c, ok (leaf c) ∧ ∀ t, within c t ↔ within a t ∨ within b t := by
  have sub (n : ℕ) (p : Point) (t : Raw) (m : within (.inl n) t) : prior t p := by
    obtain ⟨_,rfl,_⟩ := m; exact prior_pure _ p
  rcases a with n|p <;> rcases b with m|q
  · obtain ⟨k,d⟩ := binary n m
    refine ⟨.inl k,base_ok k,fun t => ?_⟩; simp only [within,d]; grind
  · exact ⟨_,j,fun t => (or_iff_right_of_imp (sub n q t)).symm⟩
  · exact ⟨_,i,fun t => (or_iff_left_of_imp (sub m p t)).symm⟩
  rcases le_total p q with e|e
  · exact ⟨_,j,fun t => (or_iff_right_of_imp (fun h r m => (h r m).trans_le e)).symm⟩
  exact ⟨_,i,fun t => (or_iff_left_of_imp (fun h r m => (h r m).trans_le e)).symm⟩

theorem merge (i : ok x) (j : ok y) : ∃ z, ok z ∧ ∀ t, rel t z ↔ rel t x ∨ rel t y := by
  obtain ⟨c,d,e⟩ := merge_head _ _ i.hd j.hd
  obtain ⟨z,k,r⟩ := make d (x.kids ++ y.kids) (by
    intro t m; rcases List.mem_append.mp m with m|m
    · exact ⟨i.kid m,(i.1.data _ m).2.1⟩
    exact ⟨j.kid m,(j.1.data _ m).2.1⟩)
  exact ⟨z,k,fun t => by rw [r,e,List.mem_append,rel,rel]; tauto⟩

def nil := pure (R5KFairOrdinal.N 0)
theorem empty (t : Raw) : ¬rel t nil := by
  rw [nil,rel_pure]; rintro ⟨_,_,m⟩; exact R5KFairOrdinal.empty _ m
theorem single (h : ok x) : ∃ z, ok z ∧ ∀ t, rel t z ↔ t = x := by
  by_cases e : x.pts = []
  · obtain ⟨i,rfl⟩ := (pure_iff h.1).mp e
    obtain ⟨j,d⟩ := R5KFairOrdinal.pair i i
    unfold Graph.Double at d
    exact ⟨_,base_ok j,fun t => by simp [d]⟩
  obtain ⟨z,k,r⟩ := make (base_ok (R5KFairOrdinal.N 0)) [x] (by simpa using And.intro h e)
  exact ⟨z,k,fun t => by rw [r,or_iff_right (fun j : within (.inl (R5KFairOrdinal.N 0)) t => empty t (.inl j)),List.mem_singleton]⟩

theorem pair (i : ok x) (j : ok y) : ∃ z, ok z ∧ ∀ t, rel t z ↔ t = x ∨ t = y := by
  obtain ⟨_,a,r⟩ := single i; obtain ⟨_,b,s⟩ := single j; obtain ⟨z,k,t⟩ := merge a b
  exact ⟨z,k,fun u => by rw [t,r,s]⟩

theorem union_head (a : Head) (i : ok (leaf a)) :
    ∃ z, ok z ∧ ∀ t, ok t → (rel t z ↔ ∃ b, ok b ∧ within a b ∧ rel t b) := by
  cases a with
  | inl n =>
    obtain ⟨j,d⟩ := R5KFairOrdinal.union_set n
    refine ⟨_,base_ok j,fun t _ => ?_⟩
    rw [rel_pure]; simp only [within,d]
    constructor
    · rintro ⟨_,rfl,k,m,r⟩; exact ⟨_,base_ok k,⟨k,rfl,m⟩,(rel_pure ..).mpr ⟨_,rfl,r⟩⟩
    rintro ⟨_,_,⟨k,rfl,m⟩,r⟩; obtain ⟨_,rfl,j⟩ := (rel_pure ..).mp r; exact ⟨_,rfl,k,m,j⟩
  | inr p =>
    refine ⟨_,i,fun t h => ?_⟩
    rw [rel_cap]; refine ⟨fun r => ?_,fun ⟨_,_,b,g⟩ => rel_low g b⟩
    by_cases e : t.pts = []
    · obtain ⟨n,rfl⟩ := (pure_iff h.1).mp e
      obtain ⟨j,d⟩ := R5KFairOrdinal.pair n n
      exact ⟨_,base_ok j,prior_pure _ p,(rel_pure ..).mpr ⟨_,rfl,(d n).mpr (.inl rfl)⟩⟩
    have ex : extra (.inl 0) t := ⟨e,by rintro ⟨_,rfl,_⟩; exact e rfl⟩
    refine ⟨pack (.inl 0) [t],⟨.build _ _ (by simp) (by simpa using h.1) (by simpa using ex),?_⟩,?_, .inr List.mem_cons_self⟩
    · simpa [fixed,pts_pack,pts] using h.2
    simpa [within,prior,pts_pack,pts] using r

theorem union_set (i : ok x) :
    ∃ z, ok z ∧ ∀ t, ok t → (rel t z ↔ ∃ b, ok b ∧ rel b x ∧ rel t b) := by
  have g (l : List Raw) (d : ∀ b ∈ l, ok b) : ∃ z, ok z ∧ ∀ t, ok t →
      (rel t z ↔ ∃ b, ok b ∧ (within x.head b ∨ b ∈ l) ∧ rel t b) := by
    induction l with
    | nil => simpa using union_head _ i.hd
    | cons a l ih =>
      have j := d a List.mem_cons_self
      obtain ⟨_,k,h⟩ := ih (fun _ m => d _ (List.mem_cons_of_mem _ m))
      obtain ⟨z,r,s⟩ := merge j k
      refine ⟨z,r,fun t m => ?_⟩; rw [s,h _ m]; simp only [List.mem_cons]; grind
  exact g x.kids fun _ m => i.kid m
end Raw
end R5KFairMobilePairs
