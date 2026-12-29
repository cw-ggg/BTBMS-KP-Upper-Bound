import R5KFairOrdinalBands
set_option autoImplicit false
noncomputable section
namespace R5KFairOrdinal

variable {b : Bool} {f : Stream} {x y : Z}

theorem short {i : ℕ} (e : digit b i = ({x,y} : Z)) : i < 3 := by
  by_contra! h
  have t (k : ℕ) (l : k < 3) : digit b k = x ∨ digit b k = y := by
    rw [← ZFSet.mem_pair,← e]; exact (block_mem _ _ _).mpr (.inr ⟨_,l.trans_le h,rfl⟩)
  have d (k j : ℕ) (e : digit b k = digit b j) := (digit_index e).2
  have := t 0 (by decide); have := t 1 (by decide); have := t 2 (by decide)
  grind

theorem not_pair (i : ℕ) : digit b i ≠ ZFSet.pair x y := by
  intro e
  have z : ∅ ∈ digit b i := by
    cases b
    · have m : ({x} : Z) ∈ digit false i := e.symm ▸ (ZFSet.mem_pair.mpr (.inl rfl) : ({x} : Z) ∈ ZFSet.pair x y)
      obtain ⟨_,l,_⟩ := (num_mem _ _).mp m; exact (num_mem _ _).mpr ⟨0,by omega,rfl⟩
    exact (upper_mem _ _).mpr (.inl ((small_mem _).mpr ⟨0,rfl⟩))
  rw [e,ZFSet.pair,ZFSet.mem_pair] at z
  apply ZFSet.notMem_empty x
  rcases z with z|z
  · rw [z]; exact ZFSet.mem_singleton.mpr rfl
  rw [z]; exact ZFSet.mem_pair.mpr (.inl rfl)

def Limit (b : Bool) (k n : ℕ) (a : Bool) (i : ℕ) :=
  i ≤ k ∨ (a = b ∧ n ≤ i ∧ i ≤ n+k)

theorem Limit.mono {a : Bool} {i n k l : ℕ} (h : Limit b k n a i) (r : k ≤ l) : Limit b l n a i := by
  unfold Limit at *; grind

theorem fixed_bound (x : Z) : ∃ k, ∀ a i, x = digit a i → i ≤ k := by
  by_cases e : ∃ a i, x = digit a i
  · obtain ⟨a,i,rfl⟩ := e
    exact ⟨i,fun _ _ e => (digit_index e).2.ge⟩
  exact ⟨0,fun a i h => (e ⟨a,i,h⟩).elim⟩

theorem Line.limit (t : Line b f) : ∃ k, ∀ n a i, f n = digit a i → Limit b k n a i := by
  cases t with
  | const x =>
    obtain ⟨k,r⟩ := fixed_bound x; exact ⟨k,fun _ _ _ e => .inl (r _ _ e)⟩
  | base k =>
    refine ⟨k,fun n a i e => .inr ?_⟩
    obtain ⟨rfl,rfl⟩ := digit_index e; exact ⟨rfl,by omega,le_rfl⟩
  | duo _ _ => exact ⟨3,fun _ _ _ e => .inl (short e.symm).le⟩

theorem fixed_children (x : Z) : ∃ k, ∀ y z : Z, x = {y,z} → ∀ a i, digit a i ∈ x → i ≤ k := by
  by_cases e : ∃ y z : Z, x = {y,z}
  · obtain ⟨y,z,rfl⟩ := e; obtain ⟨k,h⟩ := fixed_bound y; obtain ⟨l,r⟩ := fixed_bound z
    refine ⟨max k l,fun _ _ _ a i m => ?_⟩
    rcases ZFSet.mem_pair.mp m with m|m
    · exact (h _ _ m.symm).trans (le_max_left _ _)
    exact (r _ _ m.symm).trans (le_max_right _ _)
  exact ⟨0,fun y z h => (e ⟨_,_,h⟩).elim⟩

theorem Line.children (t : Line b f) : ∃ k, ∀ n (y z : Z), f n = {y,z} →
    ∀ a i, digit a i ∈ f n → Limit b k n a i := by
  cases t with
  | const x =>
    obtain ⟨k,r⟩ := fixed_children x; exact ⟨k,fun _ _ _ e _ _ m => .inl (r _ _ e _ _ m)⟩
  | base k =>
    refine ⟨3,fun n y z e a i m => .inl ?_⟩
    have u := short e
    cases b
    · obtain ⟨j,l,d⟩ := (num_mem _ _).mp m
      have := (digit_index (a := false) d).2; omega
    have many (j) := (upper_mem _ (n+k)).mpr (.inl ((small_mem _).mpr ⟨j,rfl⟩))
    have d (j) : num j = y ∨ num j = z := ZFSet.mem_pair.mp (e ▸ many j)
    have h : Function.Injective num := block_inj ∅
    have := d 0; have := d 1; have := d 2; grind [Function.Injective]
  | duo j l =>
    obtain ⟨k,h⟩ := j.limit; obtain ⟨r,g⟩ := l.limit
    refine ⟨max k r,fun n _ _ _ a i m => ?_⟩
    rcases ZFSet.mem_pair.mp m with m|m
    · exact (h _ _ _ m.symm).mono (le_max_left _ _)
    exact (g _ _ _ m.symm).mono (le_max_right _ _)

def Close (k : ℕ) (a d : Bool) (i j : ℕ) :=
  i ≤ k ∨ j ≤ k ∨ a = d ∧ i ≤ j+k ∧ j ≤ i+k

theorem Close.mono {a d : Bool} {i j k r : ℕ} (h : Close k a d i j) (l : k ≤ r) : Close r a d i j := by
  unfold Close at *; grind

theorem Line.close (t : Line b f) : ∃ k, ∀ n a d i j,
    f n = ZFSet.pair (digit a i) (digit d j) → Close k a d i j := by
  cases t with
  | base r => exact ⟨0,fun _ _ _ _ _ e => (not_pair _ e).elim⟩
  | const x =>
    by_cases e : ∃ a d i j, x = ZFSet.pair (digit a i) (digit d j)
    · obtain ⟨a,d,i,j,rfl⟩ := e
      exact ⟨i,fun _ _ _ _ _ h => .inl (digit_index (ZFSet.pair_injective h).1).2.ge⟩
    exact ⟨0,fun _ _ _ _ _ h => (e ⟨_,_,_,_,h⟩).elim⟩
  | @duo f g u v =>
    obtain ⟨k,h⟩ := u.children; obtain ⟨l,r⟩ := v.children
    refine ⟨max k l,fun n a d i j e => ?_⟩
    have m : ({digit a i,digit d j} : Z) ∈ ({f n,g n} : Z) := by
      change ({f n,g n} : Z) = _ at e; rw [e,ZFSet.pair,ZFSet.mem_pair]; exact .inr rfl
    have t : ∀ c p, digit c p ∈ ({digit a i,digit d j} : Z) → Limit b (max k l) n c p := by
      intro c p q
      rcases ZFSet.mem_pair.mp m with m|m
      · exact (h n _ _ m.symm _ _ (m ▸ q)).mono (le_max_left _ _)
      exact (r n _ _ m.symm _ _ (m ▸ q)).mono (le_max_right _ _)
    have := t a i (ZFSet.mem_pair.mpr (.inl rfl))
    have := t d j (ZFSet.mem_pair.mpr (.inr rfl))
    unfold Limit Close at *; grind

theorem Slim.bound {s : Set Z} (t : Slim s) : ∃ k, ∀ a d i j,
    ZFSet.pair (digit a i) (digit d j) ∈ s → Close k a d i j := by
  induction t with
  | lane h =>
    obtain ⟨k,r⟩ := h.close; exact ⟨k,fun _ _ _ _ ⟨_,e⟩ => r _ _ _ _ _ e⟩
  | sub _ t ih =>
    obtain ⟨k,r⟩ := ih; exact ⟨k,fun _ _ _ _ m => r _ _ _ _ (t m)⟩
  | join _ _ h j =>
    obtain ⟨k,r⟩ := h; obtain ⟨l,g⟩ := j
    refine ⟨max k l,fun a d i j m => ?_⟩
    exact m.elim (fun e => (r _ _ _ _ e).mono (le_max_left _ _))
      (fun e => (g _ _ _ _ e).mono (le_max_right _ _))

end R5KFairOrdinal
