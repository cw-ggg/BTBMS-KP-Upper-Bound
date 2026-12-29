import OrdinalBridge.Cap.Cap

/-! A tree of period-three rows. Each node may end in a diagram attached at
its own coordinate. The current open branch records every earlier sibling. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Forest
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j h t u : ℕ} {C : Env X} {V B Y A : Diagram}

def attach (u : ℕ) (B Y : Diagram) := B ++ Y.map (pushLine fun i => if i = 0 then u+1 else u+B.length+i)

inductive Head : ℕ → ℕ → ℕ → Diagram → Prop
  | first (u : ℕ) : Head (u+1) 0 u [⟨1,[0,1,u+1],[]⟩]
  | pair (h u : ℕ) : Head h h u [⟨2,[0,1,h,u+1],[]⟩]
  | triple (h t u : ℕ) (p : 0 < t) : Head h t u (lead h t u)

def After (W : Static L ((· < ·) : X → X → Prop)) (k : ℕ) (z : X)
    (T J : Finset X) (Y : Diagram) :=
  Path IBLP.D Y ∧ Index W k z J (R Y) ∧ ∀ r ∈ J, Below T r

inductive Tree (W : Static L ((· < ·) : X → X → Prop)) (k q : ℕ) :
    ℕ → ℕ → ℕ → X → X → Finset X → Diagram → Prop
  | tip {h t u : ℕ} {y z : X} {B : Diagram} : Head h t u B → W.edge q y z → Tree W k q h t u y z {z} B
  | add {h t u : ℕ} {y z v : X} {S T J : Finset X} {B A Y : Diagram} : Tree W k q h t u y z S B →
      Tree W k q h (u+1) (u+B.length) z v T A → Below S v → After W k v T J Y →
      Tree W k q h t u y z (S ∪ (T ∪ J)) (B ++ attach (u+B.length) A Y)

inductive Site (W : Static L ((· < ·) : X → X → Prop)) (k q : ℕ) (x : X) :
    ℕ → ℕ → X → Finset X → Diagram → Prop
  | base {V : Diagram} {S : Finset X} : 0 < V.length → Strong W (insert x S) (R V) → (∀ t ∈ S, W.edge k x t) →
      Site W k q x (V.length+1) 0 x S V
  | push {h t : ℕ} {y z : X} {S T : Finset X} {V B : Diagram} : Site W k q x h t y S V → Tree W k q h t V.length y z T B → Below S z →
      Site W k q x h (V.length+1) z (S ∪ T) (V ++ B)

variable {l : L k q}

theorem Tree.mem (r : Tree W k q h t u y z T B) : z ∈ T := by
  induction r with
  | tip => simp
  | add _ _ _ _ ih _ => exact Finset.mem_union_left _ ih

theorem Tree.edge (r : Tree W k q h t u y z T B) : W.edge q y z := by
  induction r with
  | tip _ e => exact e
  | add _ _ _ _ ih _ => exact ih

theorem Tree.nz (r : Tree W k q h t u y z T B) : B ≠ [] := by
  induction r with
  | tip h _ => cases h <;> simp [lead]
  | add _ _ _ _ ih _ => simp [ih]

theorem Tree.low (r : Tree W k q h t u y z T B) (l : L k q) : ∀ v ∈ T, W.edge k y v := by
  induction r with
  | tip _ e => simpa using W.weaken e l
  | add a c _ o i j =>
    have f := W.weaken a.edge l
    have g := W.trans f (W.weaken c.edge l)
    exact Finset.forall_mem_union.mpr ⟨i,Finset.forall_mem_union.mpr
      ⟨fun _ ht => W.trans f (j _ ht),fun _ ht => W.trans g (o.2.1.2 _ ht)⟩⟩

theorem Tree.min (r : Tree W k q h t u y z T B) (l : L k q) : ∀ v ∈ T, z ≤ v := by
  induction r with
  | tip => simp
  | add a c _ o i _ =>
    exact Finset.forall_mem_union.mpr ⟨i,Finset.forall_mem_union.mpr ⟨fun _ ht => (W.valid (c.low l _ ht)).le,
      fun _ ht => (W.valid c.edge).le.trans (W.valid (o.2.1.2 _ ht)).le⟩⟩

theorem Site.mem (s : Site W k q x h t y I V) : y ∈ insert x I := by
  cases s with
  | base => simp
  | push _ r _ => exact Finset.mem_insert_of_mem (Finset.mem_union_right _ r.mem)

theorem Site.high (s : Site W k q x h t y I V) (e : W.edge q y z) : W.edge q x z := by
  induction s generalizing z with
  | base => exact e
  | push _ r _ ih => exact W.trans (ih r.edge) e

theorem Site.low (s : Site W k q x h t y I V) (l : L k q) : ∀ v ∈ I, W.edge k x v := by
  induction s with
  | base _ _ e => exact e
  | push a r _ ih =>
    refine Finset.forall_mem_union.mpr ⟨ih,?_⟩
    rcases Finset.mem_insert.mp a.mem with h|h
    · subst_vars; exact r.low l
    exact fun _ ht => W.trans (ih _ h) (r.low l _ ht)

theorem After.support (h : After W k z T J Y) (m : z ∈ T) :
    ∃ K, ∀ f, Copy W K (T ∪ J) f → After W k (f z) (T.image f) (J.image f) Y := by
  obtain ⟨A,d⟩ := h.2.1.support
  refine ⟨A,fun f c => ⟨h.1,d f (c.restrict le_rfl (Finset.insert_subset (Finset.mem_union_left _ m) Finset.subset_union_right)),?_⟩⟩
  intro t ht v hv
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
  exact c.inc _ (Finset.mem_union_left _ hb) _ (Finset.mem_union_right _ ha) (h.2.2 a ha _ hb)

theorem Tree.support (r : Tree W k q h t u y z T B) :
    ∃ K, ∀ f, Copy W K (insert y T) f → Tree W k q h t u (f y) (f z) (T.image f) B := by
  induction r with
  | tip h e =>
    refine ⟨{q},fun f c => ?_⟩
    rw [Finset.image_singleton]
    exact .tip h (c.keep _ (by simp) _ (by simp) _ (by simp) e)
  | @add t u y z v S T J B A Y r w b a i j =>
    obtain ⟨K,ik⟩ := i
    obtain ⟨L,jl⟩ := j
    obtain ⟨M,am⟩ := a.support w.mem
    refine ⟨(K ∪ L) ∪ M,fun f c => ?_⟩
    have s : S ⊆ insert y (S ∪ (T ∪ J)) := Finset.subset_union_left.trans (Finset.subset_insert ..)
    have o : T ∪ J ⊆ insert y (S ∪ (T ∪ J)) := Finset.subset_union_right.trans (Finset.subset_insert ..)
    have t' := Finset.subset_union_left.trans o
    rw [Finset.image_union,Finset.image_union]
    refine .add (ik f (c.restrict (Finset.subset_union_left.trans Finset.subset_union_left)
      (Finset.insert_subset_insert _ Finset.subset_union_left)))
      (jl f (c.restrict (Finset.subset_union_right.trans Finset.subset_union_left) (Finset.insert_subset (s r.mem) t')))
      ?_ (am f (c.restrict Finset.subset_union_right o))
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    exact c.inc _ (s hx) _ (t' w.mem) (b _ hx)

theorem Site.support (r : Site W k q x h t y I V) :
    ∃ K, ∀ f, Copy W K (insert x I) f → Site W k q (f x) h t (f y) (I.image f) V := by
  induction r with
  | @base V S v a e =>
    obtain ⟨K,t⟩ := a.support
    refine ⟨insert k K,fun f c => ?_⟩
    have h := t f (c.restrict (Finset.subset_insert ..) le_rfl)
    rw [Finset.image_insert] at h
    refine .base v h ?_
    intro w hw
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hw
    exact c.keep k (by simp) _ (Finset.mem_insert_self ..) _ (Finset.mem_insert_of_mem hu) (e _ hu)
  | @push h t y z S T V B a r b ih =>
    obtain ⟨K,d⟩ := ih
    obtain ⟨M,o⟩ := r.support
    refine ⟨K ∪ M,fun f c => ?_⟩
    have i : insert x S ⊆ insert x (S ∪ T) := Finset.insert_subset_insert _ Finset.subset_union_left
    have j : T ⊆ insert x (S ∪ T) := Finset.subset_union_right.trans (Finset.subset_insert ..)
    rw [Finset.image_union]
    refine .push (d f (c.restrict Finset.subset_union_left i))
      (o f (c.restrict Finset.subset_union_right (Finset.insert_subset (i a.mem) j))) ?_
    intro w hw
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hw
    exact c.inc _ (i (Finset.mem_insert_of_mem hu)) _ (j r.mem) (b _ hu)

theorem Site.bounds (s : Site W k q x h t y I V) : 0 < V.length ∧ t ≤ V.length ∧ h ≤ V.length+1 := by
  induction s with
  | base a _ _ => exact ⟨a,Nat.zero_le _,le_rfl⟩
  | push _ r _ ih =>
    have := List.length_pos_iff.mpr r.nz
    rw [List.length_append];omega

#print axioms Site.support
end
end OrdinalBridge.TbmsLower.Higher.Multi.Forest
