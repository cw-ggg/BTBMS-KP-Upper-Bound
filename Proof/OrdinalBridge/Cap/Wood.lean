import OrdinalBridge.Cap.Keys

/-! Trees and open branches with a finite stack of active attachment points. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Nested
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open Forest (attach After join_eq tail_step)
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j t u a b h : ℕ} {C : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ}
variable {m P o F H : Key} {d c e i : ℕ}
inductive Tree (W : Static L ((· < ·) : X → X → Prop)) (k q : ℕ) (ρ : ℕ → ℕ) :
    Key → ℕ → ℕ → X → X → Finset X → Diagram → Key → Prop
  | tip {m o : Key} {t u : ℕ} {y z : X} {B : Diagram} : Global m t u o B → W.edge q y z → Tree W k q ρ m t u y z {z} B o
  | knot {m P o : Key} {a b d t u : ℕ} {y z : X} {B : Diagram} : Use m P a b d → Local P a b d t u o B →
      W.edge (ρ (P.size+1)) y z → W.edge q y z → Tree W k q ρ m t u y z {z} B o
  | add {m o d : Key} {t u : ℕ} {y z v : X} {S T J : Finset X} {B A Y : Diagram} : Tree W k q ρ m t u y z S B o →
      Tree W k q ρ o (u+1) (u+B.length) z v T A d → Below S v → After W k v T J Y →
      Tree W k q ρ m t u y z (S ∪ (T ∪ J)) (B ++ attach (u+B.length) A Y) o

inductive Site (W : Static L ((· < ·) : X → X → Prop)) (k q : ℕ) (ρ : ℕ → ℕ) (x : X) :
    Key → ℕ → X → Finset X → Diagram → Prop
  | base {V : Diagram} {S : Finset X} : 0 < V.length → Strong W (insert x S) (R V) → (∀ t ∈ S, W.edge k x t) →
      Site W k q ρ x blank 0 x S V
  | push {m o : Key} {t : ℕ} {y z : X} {S T : Finset X} {V B : Diagram} : Site W k q ρ x m t y S V → Tree W k q ρ m t V.length y z T B o → Below S z →
      Site W k q ρ x o (V.length+1) z (S ∪ T) (V ++ B)


theorem Tree.mem (r : Tree W k q ρ m t u y z T B o) : z ∈ T := by
  induction r with
  | tip | knot => simp
  | add _ _ _ _ ih _ => exact Finset.mem_union_left _ ih

theorem Tree.edge (r : Tree W k q ρ m t u y z T B o) : W.edge q y z := by
  induction r with
  | tip _ e | knot _ _ _ e => exact e
  | add _ _ _ _ ih _ => exact ih

theorem Tree.nz (r : Tree W k q ρ m t u y z T B o) : B ≠ [] := by
  induction r with
  | tip h _ => cases h <;> simp [lead]
  | knot _ h _ _ => cases h <;> simp
  | add _ _ _ _ ih _ => simp [ih]

theorem Tree.low (r : Tree W k q ρ m t u y z T B o) (l : L k q) : ∀ v ∈ T, W.edge k y v := by
  induction r with
  | tip _ e | knot _ _ _ e => simpa using W.weaken e l
  | add a c _ o i j =>
    have f := W.weaken a.edge l
    have g := W.trans f (W.weaken c.edge l)
    exact Finset.forall_mem_union.mpr ⟨i,Finset.forall_mem_union.mpr
      ⟨fun _ ht => W.trans f (j _ ht),fun _ ht => W.trans g (o.2.1.2 _ ht)⟩⟩

theorem Tree.min (r : Tree W k q ρ m t u y z T B o) (l : L k q) : ∀ v ∈ T, z ≤ v := by
  induction r with
  | tip | knot => simp
  | add a c _ o i _ =>
    exact Finset.forall_mem_union.mpr ⟨i,Finset.forall_mem_union.mpr ⟨fun _ ht => (W.valid (c.low l _ ht)).le,
      fun _ ht => (W.valid c.edge).le.trans (W.valid (o.2.1.2 _ ht)).le⟩⟩

theorem Site.mem (s : Site W k q ρ x m t y I V) : y ∈ insert x I := by
  cases s with
  | base => simp
  | push _ r _ => exact Finset.mem_insert_of_mem (Finset.mem_union_right _ r.mem)

theorem Site.high (s : Site W k q ρ x m t y I V) (e : W.edge q y z) : W.edge q x z := by
  induction s generalizing z with
  | base => exact e
  | push _ r _ ih => exact W.trans (ih r.edge) e

theorem Site.low (s : Site W k q ρ x m t y I V) (l : L k q) : ∀ v ∈ I, W.edge k x v := by
  induction s with
  | base _ _ e => exact e
  | push a r _ ih =>
    refine Finset.forall_mem_union.mpr ⟨ih,?_⟩
    rcases Finset.mem_insert.mp a.mem with h|h
    · subst_vars; exact r.low l
    exact fun _ ht => W.trans (ih _ h) (r.low l _ ht)

theorem Tree.support (r : Tree W k q ρ m t u y z T B o) :
    ∃ K, ∀ f, Copy W K (insert y T) f → Tree W k q ρ m t u (f y) (f z) (T.image f) B o := by
  induction r with
  | tip h e =>
    refine ⟨{q},fun f c => ?_⟩
    rw [Finset.image_singleton]
    exact .tip h (c.keep _ (by simp) _ (by simp) _ (by simp) e)
  | @knot m P o _ _ _ _ _ _ _ _ a h e f =>
    refine ⟨{q,ρ (P.size+1)},fun g c => ?_⟩
    rw [Finset.image_singleton]
    exact .knot a h (c.keep (ρ (P.size+1)) (by simp) _ (by simp) _ (by simp) e) (c.keep q (by simp) _ (by simp) _ (by simp) f)
  | @add m o d t u y z v S T J B A Y r w b a i j =>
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

theorem Site.support (r : Site W k q ρ x m t y I V) :
    ∃ K, ∀ f, Copy W K (insert x I) f → Site W k q ρ (f x) m t (f y) (I.image f) V := by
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
  | @push m o t y z S T V B a r b ih =>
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


def Valid (m : Key) (t : ℕ) := (t = 0 ∧ m = blank) ∨ (Good m t ∧ m.h ≤ t)

theorem Valid.use (w : Valid m t) (l : Use m P a b d) : Good m t ∧ Low P a ∧ a < b ∧ b ≤ d ∧ d ≤ t := by
  rcases w with ⟨_,rfl⟩|⟨g,_⟩
  · have p := l.len;exact False.elim (Nat.not_lt_zero _ p)
  exact ⟨g,g.2 _ _ _ _ l⟩

theorem empty_good (p : 1 < h) (t : ℕ) : Good ⟨h,[]⟩ t :=
  ⟨p,fun _ _ _ _ l => False.elim (Nat.not_lt_zero _ l.len)⟩

theorem Tree.ok (w : Tree W k q ρ m t u y z T B o) (p : 0 < u) (l : t ≤ u) (g : Valid m t) :
    Good o (u+1) ∧ o.h ≤ u+1 := by
  induction w with
  | tip head _ =>
    cases head with
    | first => exact ⟨empty_good (by omega) _,le_rfl⟩
    | pair h _ j =>
      rcases g with ⟨_,_⟩|⟨g,_⟩
      · omega
      exact ⟨empty_good g.1 _,by simp only;omega⟩
    | triple m t u j =>
      rcases g with ⟨_,_⟩|⟨g,_⟩
      · omega
      exact ⟨(empty_good g.1 0).add ⟨j,by simp⟩ (by omega) le_rfl le_rfl (by omega),by simp only [Key.add];omega⟩
  | @knot m P o a b d t u y z B a' h _ _ =>
    obtain ⟨g,r,ab,bd,dt⟩ := g.use a'
    have pg := g.sub a'.tail
    have ph := r.1
    refine ⟨?_,by cases h <;> simp only [Key.add] <;> omega⟩
    cases h with
    | one => exact pg.add r ab (by omega) le_rfl (by omega)
    | two => exact pg.add r ab bd (by omega) (by omega)
    | three _ _ j => exact (g.sub a').add (r.add ab bd j) (by omega) le_rfl le_rfl (by omega)
  | add _ _ _ _ ih _ => exact ih p l g

theorem Site.bounds (s : Site W k q ρ x m t y I V) : 0 < V.length ∧ t ≤ V.length ∧ Valid m t := by
  induction s with
  | base a _ _ => exact ⟨a,Nat.zero_le _,.inl ⟨rfl,rfl⟩⟩
  | push _ r _ ih =>
    have := List.length_pos_iff.mpr r.nz
    rw [List.length_append];exact ⟨by omega,by omega,.inr (r.ok ih.1 ih.2.1 ih.2.2)⟩

#print axioms Tree.ok
#print axioms Site.support
end
end OrdinalBridge.TbmsLower.Higher.Multi.Nested
