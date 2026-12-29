import R5TbmsPool

/- 下文由 derive.py 取自 Ordinal-Comparison-Lean/extensions/Grove*.lean。
   起始规则携带 Next.Fund，允许在同一模型对任意可平移块重启。 -/
/- GroveLayer.lean -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open Nested
open Forest (attach After join_eq tail_step)
open More (Trail ValidTail body body_len relocate span_pos Bands Entry)
open scoped Ordinal
noncomputable section

variable {δ : Bands}
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j t u a b h : ℕ} {C : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ}
variable {m P o F H : Key} {d c e i : ℕ}
inductive Layer (δ : Bands) (W : Static L ((· < ·) : X → X → Prop)) (k q : ℕ) (ρ : ℕ → ℕ) :
    Key → ℕ → ℕ → X → X → Finset X → Diagram → Key → Prop
  | init {u : ℕ} {y z v : X} {G : Next.Root} : Next.Fund G W k q → W.edge q y z → W.edge q z v →
      Layer δ W k q ρ Nested.blank 0 u y z {z,v} (G.body u) ⟨u+1,[]⟩
  | bundle {m o : Key} {t a b u : ℕ} {i : Trail} {y z : X} {v : Finset X} : Entry m t a b u o →
      (ValidTail i ∧ i ≠ []) →
      W.edge δ.base y z → Index W δ.high z v (More.mass i) → W.edge (ρ m.size) y z → W.edge q y z → L q δ.high →
      Layer δ W k q ρ m t u y z (insert z v) (body a b u i) o
  | tip {m o : Key} {t u : ℕ} {y z : X} {B : Diagram} : Global m t u o B → W.edge q y z → Layer δ W k q ρ m t u y z {z} B o
  | knot {m P o : Key} {a b d t u : ℕ} {y z : X} {B : Diagram} : Use m P a b d → Local P a b d t u o B →
      W.edge (ρ (P.size+1)) y z → W.edge q y z → Layer δ W k q ρ m t u y z {z} B o
  | add {m o d : Key} {t u : ℕ} {y z v : X} {S T J : Finset X} {B A Y : Diagram} : Layer δ W k q ρ m t u y z S B o →
      Layer δ W k q ρ o (u+1) (u+B.length) z v T A d → Below S v → After W k v T J Y →
      Layer δ W k q ρ m t u y z (S ∪ (T ∪ J)) (B ++ attach (u+B.length) A Y) o

inductive Seat (δ : Bands) (W : Static L ((· < ·) : X → X → Prop)) (k q : ℕ) (ρ : ℕ → ℕ) (x : X) :
    Key → ℕ → X → Finset X → Diagram → Prop
  | base {V : Diagram} {S : Finset X} : 0 < V.length → Strong W (insert x S) (R V) → (∀ t ∈ S, W.edge k x t) →
      Seat δ W k q ρ x Nested.blank 0 x S V
  | push {m o : Key} {t : ℕ} {y z : X} {S T : Finset X} {V B : Diagram} : Seat δ W k q ρ x m t y S V → Layer δ W k q ρ m t V.length y z T B o → Below S z →
      Seat δ W k q ρ x o (V.length+1) z (S ∪ T) (V ++ B)


theorem Layer.mem (r : Layer δ W k q ρ m t u y z T B o) : z ∈ T := by
  induction r with
  | init => simp
  | bundle | tip | knot => simp
  | add _ _ _ _ ih _ => exact Finset.mem_union_left _ ih

theorem Layer.edge (r : Layer δ W k q ρ m t u y z T B o) : W.edge q y z := by
  induction r with
  | init _ e _ => exact e
  | bundle _ _ _ _ _ e _ | tip _ e | knot _ _ _ e => exact e
  | add _ _ _ _ ih _ => exact ih

theorem Layer.nz (r : Layer δ W k q ρ m t u y z T B o) : B ≠ [] := by
  induction r with
  | @init u _ _ _ G _ _ _ => exact G.nz u
  | bundle => exact List.ne_nil_of_length_pos (by rw [body_len];exact span_pos _)
  | tip h _ => cases h <;> simp [lead]
  | knot _ h _ _ => cases h <;> simp
  | add _ _ _ _ ih _ => simp [ih]

theorem Layer.low (r : Layer δ W k q ρ m t u y z T B o) (l : L k q) : ∀ v ∈ T, W.edge k y v := by
  induction r with
  | init _ e h => simp [W.weaken e l,W.weaken (W.trans e h) l]
  | bundle _ _ _ idx _ e h => exact (Finset.forall_mem_insert ..).mpr ⟨W.weaken e l,fun _ ht => W.weaken (W.trans e (W.weaken (idx.2 _ ht) h)) l⟩
  | tip _ e | knot _ _ _ e => simpa using W.weaken e l
  | add a c _ o i j =>
    have f := W.weaken a.edge l
    have g := W.trans f (W.weaken c.edge l)
    exact Finset.forall_mem_union.mpr ⟨i,Finset.forall_mem_union.mpr
      ⟨fun _ ht => W.trans f (j _ ht),fun _ ht => W.trans g (o.2.1.2 _ ht)⟩⟩

theorem Layer.min (r : Layer δ W k q ρ m t u y z T B o) (l : L k q) : ∀ v ∈ T, z ≤ v := by
  induction r with
  | init _ _ h => simp [(W.valid h).le]
  | bundle _ _ _ idx _ _ _ => exact (Finset.forall_mem_insert ..).mpr ⟨le_rfl,fun _ ht => (W.valid (idx.2 _ ht)).le⟩
  | tip | knot => simp
  | add a c _ o i _ =>
    exact Finset.forall_mem_union.mpr ⟨i,Finset.forall_mem_union.mpr ⟨fun _ ht => (W.valid (c.low l _ ht)).le,
      fun _ ht => (W.valid c.edge).le.trans (W.valid (o.2.1.2 _ ht)).le⟩⟩

theorem Seat.mem (s : Seat δ W k q ρ x m t y I V) : y ∈ insert x I := by
  cases s with
  | base => simp
  | push _ r _ => exact Finset.mem_insert_of_mem (Finset.mem_union_right _ r.mem)

theorem Seat.high (s : Seat δ W k q ρ x m t y I V) (e : W.edge q y z) : W.edge q x z := by
  induction s generalizing z with
  | base => exact e
  | push _ r _ ih => exact W.trans (ih r.edge) e

theorem Seat.low (s : Seat δ W k q ρ x m t y I V) (l : L k q) : ∀ v ∈ I, W.edge k x v := by
  induction s with
  | base _ _ e => exact e
  | push a r _ ih =>
    refine Finset.forall_mem_union.mpr ⟨ih,?_⟩
    rcases Finset.mem_insert.mp a.mem with h|h
    · subst_vars; exact r.low l
    exact fun _ ht => W.trans (ih _ h) (r.low l _ ht)

theorem Layer.support (r : Layer δ W k q ρ m t u y z T B o) :
    ∃ K, ∀ f, Copy W K (insert y T) f → Layer δ W k q ρ m t u (f y) (f z) (T.image f) B o := by
  induction r with
  | init fund e h =>
    refine ⟨{q},fun f c => ?_⟩
    rw [Finset.image_insert,Finset.image_singleton]
    exact .init fund (c.keep _ (by simp) _ (by simp) _ (by simp) e) (c.keep _ (by simp) _ (by simp) _ (by simp) h)
  | @bundle m o t a b u i y z v ent valid d n p e h =>
    obtain ⟨A,g⟩ := n.support
    refine ⟨insert q (insert δ.base (insert (ρ m.size) A)),fun f c => ?_⟩
    rw [Finset.image_insert]
    exact .bundle ent valid (c.keep _ (by simp) _ (by simp) _ (by simp) d)
      (g f (c.restrict ((Finset.subset_insert ..).trans ((Finset.subset_insert ..).trans
        (Finset.subset_insert ..))) (Finset.subset_insert ..))) (c.keep _ (by simp) _ (by simp) _ (by simp) p)
      (c.keep _ (by simp) _ (by simp) _ (by simp) e) h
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

theorem Seat.support (r : Seat δ W k q ρ x m t y I V) :
    ∃ K, ∀ f, Copy W K (insert x I) f → Seat δ W k q ρ (f x) m t (f y) (I.image f) V := by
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


theorem Layer.ok (w : Layer δ W k q ρ m t u y z T B o) (p : 0 < u) (l : t ≤ u) (g : Valid m t) :
    Good o (u+1) ∧ o.h ≤ u+1 := by
  induction w with
  | init => exact ⟨empty_good (by omega) _,le_rfl⟩
  | bundle ent valid _ _ _ _ _ =>
    cases ent with
    | global => exact ⟨empty_good (by omega) _,le_rfl⟩
    | localAt _ use =>
      obtain ⟨g,r,ab,_,_⟩ := g.use use
      have ph := r.1
      exact ⟨(g.sub use.tail).add r ab (by omega) le_rfl (by omega),by simp only [Key.add];omega⟩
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

theorem Seat.bounds (s : Seat δ W k q ρ x m t y I V) : 0 < V.length ∧ t ≤ V.length ∧ Valid m t := by
  induction s with
  | base a _ _ => exact ⟨a,Nat.zero_le _,.inl ⟨rfl,rfl⟩⟩
  | push _ r _ ih =>
    have := List.length_pos_iff.mpr r.nz
    rw [List.length_append];exact ⟨by omega,by omega,.inr (r.ok ih.1 ih.2.1 ih.2.2)⟩

#print axioms Layer.ok
#print axioms Seat.support

variable {f : ℕ → ℕ} {n : ℕ}
theorem Layer.move (r : Layer δ W k q ρ m t u y z T B o) (l : Lift f u n) (p : Safe (Clear f) m) :
    Layer δ W k q ρ (m.move f) (f t) (u+n) y z T (B.map (pushLine f)) (o.move f) ∧ Safe (Clear f) o := by
  induction r with
  | @init u _ _ _ G fund e h =>
    refine ⟨?_,⟨l.clear,by simp⟩⟩
    simp only [G.move l,Key.move,Nested.blank,l.zero,l.next,List.map_nil];exact .init fund e h
  | @bundle m o t a b u i y z v ent valid d n r e h =>
    have e' : W.edge (ρ (m.move f).size) y z := by simpa using r
    rw [relocate l.high]
    cases ent with
    | global =>
      refine ⟨?_,⟨l.clear,by simp⟩⟩
      simp only [Key.move,Nested.blank,l.zero,l.one,l.next,List.map_nil]
      exact .bundle (.global _) valid d n r e h
    | localAt _ use =>
      refine ⟨?_,(p.sub use.tail).add _ _ l.clear⟩
      rw [Key.move_add,l.next]
      exact .bundle (.localAt _ (use.move _)) valid d n e' e h
  | tip a e =>
    cases a with
    | first =>
      refine ⟨?_,⟨l.clear,by simp⟩⟩
      simp only [Key.move,Nested.blank,pushLine,List.map_cons,List.map_nil,l.zero,l.one,l.next];exact .tip (.first _) e
    | pair h u a =>
      refine ⟨?_,p⟩
      simp only [Key.move,pushLine,List.map_cons,List.map_nil,l.zero,l.one,l.next];exact .tip (.pair _ _ (l.pos a)) e
    | triple m t u a =>
      refine ⟨?_,Safe.add (m:=⟨_,[]⟩) ⟨p.1,by simp⟩ _ _ l.clear⟩
      rw [Key.move_add]
      simp only [Key.move,lead,pushLine,List.map_cons,List.map_nil,l.zero,l.one,l.next]
      exact .tip (.triple _ _ _ (p.1 _ a)) e
  | @knot m P o a b d t u y z B use g e w =>
    have r := use.move f
    have e' : W.edge (ρ ((P.move f).size+1)) y z := by simpa using e
    cases g with
    | one =>
      refine ⟨?_,(p.sub use.tail).add _ _ l.clear⟩
      simp only [Key.move_add,pushLine,List.map_cons,List.map_nil,l.next];exact .knot r (.one _) e' w
    | two =>
      refine ⟨?_,p.sub use⟩
      simp only [Key.move_add,pushLine,List.map_cons,List.map_nil,l.next];exact .knot r (.two ..) e' w
    | three _ _ j =>
      refine ⟨?_,(p.sub use).add _ _ l.clear⟩
      simp only [Key.move_add,pushLine,List.map_cons,List.map_nil,l.next]
      exact .knot r (.three _ _ (p.use use _ j)) e' w
  | @add m o d t u y z v S T J B A Y r w b a i j =>
    have l' : Lift f (u+B.length) n := ⟨l.zero,l.one,l.mono,fun x hx => l.high x (by omega)⟩
    obtain ⟨r',p'⟩ := i l p
    have w' := (j l' p').1
    rw [l.next] at w'
    rw [List.map_append,l'.attach,show u+B.length+n=u+n+B.length by omega] at *
    exact ⟨by simpa only [List.length_map] using Layer.add r' (by simpa only [List.length_map] using w') b a,p'⟩


theorem Seat.fixed (s : Seat δ W k q ρ x m t y I V) (f : ℕ → ℕ) (g : ∀ i, i ≤ V.length → f i = i) :
    m.move f = m := by
  rcases s.bounds.2.2 with ⟨_,rfl⟩|⟨w,p⟩
  · simp [Nested.blank,Key.move,g _ (Nat.zero_le _)]
  exact Key.fixed (w.low p) (fun i hi => g i (hi.trans s.bounds.2.1))
theorem Layer.slide_copy (s : Seat δ W k q ρ x m t y I V) (r : Layer δ W k q ρ m t V.length y z T B o) (N i : ℕ) :
    ∃ d, Layer δ W k q ρ m t (V.length+i*N) y z T (B.map (pushLine (slide (V.length+1) N i))) d := by
  let f := slide (V.length+1) N i
  have g : ∀ a, a ≤ V.length → f a = a := fun _ h => if_pos (by omega)
  have l : Lift f V.length (i*N) := ⟨g 0 (Nat.zero_le _),g 1 s.bounds.1,
    by intro a b ab;unfold f slide;split_ifs <;> omega,fun a ha => if_neg (by omega)⟩
  have hf : ∀ j, Clear f j := by intro j a ha;unfold f slide;split_ifs <;> omega
  have h := (r.move l ⟨hf _,fun _ _ => hf _⟩).1
  rw [s.fixed f g,g t s.bounds.2.1] at h
  exact ⟨_,h⟩
#print axioms Layer.move
#print axioms Layer.slide_copy
end
end OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition

/- GroveRepeat.lean -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open Nested
open Forest (attach After join_eq tail_step)
open More (Bands)
open scoped Ordinal
noncomputable section
variable {δ : Bands}
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j t u a h : ℕ} {ρ : ℕ → ℕ} {C : Env X} {V B Y A : Diagram} {m o d e₀ : Key}
variable {b : Ordinal.{0}} {D : Env X}
def Prior (δ : Bands) (W : Static L ((· < ·) : X → X → Prop)) (k q : ℕ) (ρ : ℕ → ℕ) (b : Ordinal.{0}) :=
  ∀ {x m t y z I T J V B Y o}, Seat δ W k q ρ x m t y I V → Layer δ W k q ρ m t V.length y z T B o →
  Below I z → After W k z T J Y → Path IBLP.D (V ++ attach V.length B Y) →
  R (V ++ attach V.length B Y) < b → Strong W (insert x (I ∪ (T ∪ J))) (R (V ++ attach V.length B Y))

theorem Seat.extend (s : Seat δ W k q ρ x m t y I V) (r : Layer δ W k q ρ m t V.length y z T B o)
    (iz : Below I z) (a : After W k z T J Y) (l : L k q)
    (u : Strong W (insert x (I ∪ (T ∪ J))) (R (V ++ attach V.length B Y))) :
    Seat δ W k q ρ x m t y (I ∪ (T ∪ J)) (V ++ attach V.length B Y) := by
  cases s with
  | base v _ e =>
    refine .base (by rw [List.length_append];omega) u ?_
    exact Finset.forall_mem_union.mpr ⟨e,Finset.forall_mem_union.mpr ⟨r.low l,
      fun _ ht => W.trans (W.weaken r.edge l) (a.2.1.2 _ ht)⟩⟩
  | push s w sy =>
    rw [List.length_append] at r
    rw [Finset.union_assoc,List.length_append,List.append_assoc]
    refine .push s (.add w r (fun _ ht => iz _ (Finset.mem_union_right _ ht)) a) ?_
    exact sy

/-- Copy the closed subtree arbitrarily many times using the cut obtained
when its trailing diagram decreases. All earlier nodes are fixed. -/
theorem replicate_tree (s : Seat δ W k q ρ x m t y I V) (r : Layer δ W k q ρ m t V.length y z T B o)
    (iz : Below I z) (a : After W k z T J Y) (l : L k q) (ih : Prior δ W k q ρ b)
    (g : All W C (insert x (I ∪ (T ∪ J)))) (e : W.edge k z v) (bt : Below (T ∪ J) v)
    (n : ℕ) (p : Path IBLP.D (series V (attach V.length B Y) (n+1)))
    (rb : R (series V (attach V.length B Y) (n+1)) < b) :
    ∃ U, All W C U ∧ Below U v ∧ Strong W U (R (series V (attach V.length B Y) (n+1))) := by
  let M := attach V.length B Y
  obtain ⟨K,d⟩ := r.support
  obtain ⟨A,mm⟩ := a.support r.mem
  have gy : Fits W C y := g _ (Finset.insert_subset_insert _ Finset.subset_union_left s.mem)
  have gt : All W C (T ∪ J) := fun _ ht => g _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ ht))
  have xt := W.valid (s.high r.edge)
  have hl : 0 < V.length := s.bounds.1
  have aux (i : ℕ) (pi : Path IBLP.D (series V M i)) (ri : R (series V M i) < b) :
      ∃ U, All W C (insert x U) ∧ Below U z ∧
        Seat δ W k q ρ x m t y U (series V M i) ∧
        (0 < i → Strong W (insert x U) (R (series V M i))) := by
    induction i with
    | zero =>
      exact ⟨I,fun _ ht => g _ (Finset.insert_subset_insert _ Finset.subset_union_left ht),iz,s,by simp⟩
    | succ i hi =>
      obtain ⟨pp,pr⟩ := Nested.earlier pi (show series V M i <+: series V M (i+1) from List.prefix_append ..) ri
      obtain ⟨U,gu,uz,site,_⟩ := hi pp pr
      let S := insert y (U ∪ (T ∪ J))
      have sub : T ∪ J ⊆ S := Finset.subset_union_right.trans (Finset.subset_insert ..)
      have my := Finset.mem_insert_self y (U ∪ (T ∪ J))
      have mz := sub (Finset.mem_union_left _ r.mem)
      have gs : All W C S := (Finset.forall_mem_insert ..).mpr
        ⟨gy,Finset.forall_mem_union.mpr ⟨fun _ hu => gu _ (Finset.mem_insert_of_mem hu),gt⟩⟩
      have bs : Below S v := (Finset.forall_mem_insert ..).mpr
        ⟨(W.valid r.edge).trans (W.valid e),Finset.forall_mem_union.mpr ⟨fun _ hu => (uz _ hu).trans (W.valid e),bt⟩⟩
      obtain ⟨f,c,gf,bf,_,fix⟩ := reflect_fixed e mz gs bs (K ∪ A)
      have w := d f (c.restrict Finset.subset_union_left (Finset.insert_subset my (Finset.subset_union_left.trans sub)))
      rw [fix _ my (W.valid r.edge)] at w
      obtain ⟨o',w'⟩ := w.slide_copy s M.length i
      rw [←series_len] at w'
      have a' := mm f (c.restrict Finset.subset_union_right sub)
      have uf : Below U (f z) := by
        intro v hv
        have mv : v ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_left _ hv)
        exact (fix _ mv (uz _ hv)).symm.trans_lt (c.inc _ mv _ mz (uz _ hv))
      have eq : series V M (i+1) = series V M i ++ attach (series V M i).length
          (B.map (pushLine (slide (V.length+1) M.length i))) Y := by
        rw [series,tile,series_len];exact congrArg (_ ++ ·) (Forest.attach_slide le_rfl _ _)
      rw [eq] at pi ri
      have b' := ih site w' uf a' pi ri
      have o := site.extend w' uf a' l b'
      rw [←eq] at o b'
      have sub' : T.image f ∪ J.image f ⊆ S.image f := by rw [←Finset.image_union];exact Finset.image_mono f sub
      refine ⟨_,?_,Finset.forall_mem_union.mpr ⟨uz,fun _ ht => bf _ (sub' ht)⟩,o,fun _ => b'⟩
      rw [←Finset.insert_union]
      exact Finset.forall_mem_union.mpr ⟨gu,fun _ ht => gf _ (sub' ht)⟩
  obtain ⟨U,gU,uz,_,rU⟩ := aux (n+1) p rb
  exact ⟨_,gU,(Finset.forall_mem_insert ..).mpr ⟨xt.trans (W.valid e),fun _ ht => (uz _ ht).trans (W.valid e)⟩,rU (by omega)⟩

#print axioms replicate_tree

theorem combo (s : Seat δ W k q ρ x m t y I V) (r : Layer δ W k q ρ m t V.length y z T B o) (iz : Below I z) :
    ∃ K, ∀ f, Copy W K (insert x (I ∪ T)) f →
      Seat δ W k q ρ (f x) m t (f y) (I.image f) V ∧ Layer δ W k q ρ m t V.length (f y) (f z) (T.image f) B o ∧
      Below (I.image f) (f z) := by
  obtain ⟨K,d⟩ := s.support
  obtain ⟨M,o⟩ := r.support
  refine ⟨K ∪ M,fun f c => ?_⟩
  have i : insert x I ⊆ insert x (I ∪ T) := Finset.insert_subset_insert _ Finset.subset_union_left
  have j : T ⊆ insert x (I ∪ T) := Finset.subset_union_right.trans (Finset.subset_insert ..)
  refine ⟨d f (c.restrict Finset.subset_union_left i),
    o f (c.restrict Finset.subset_union_right (Finset.insert_subset (i s.mem) j)),?_⟩
  intro w hw
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hw
  exact c.inc _ (i (Finset.mem_insert_of_mem hu)) _ (j r.mem) (iz _ hu)

theorem site_repeat (s : Seat δ W k q ρ x m t y I V) (r : Layer δ W k q ρ m t V.length y z T B o)
    (iz : Below I z) (l : L k q) (ih : Prior δ W k q ρ b) (g : All W C (insert x (I ∪ T)))
    (a : Global o (V.length+1) (V ++ B).length d A) (e : W.edge q z v) (o : Below (I ∪ T) v)
    (p : Path IBLP.D (V ++ B ++ A)) (hb : R (V ++ B ++ A) = b) :
    ∀ i, Room W C k x v (R ((socket V B (sound030.ofPath (p.trans (Path.append _ _))).rows r.nz).rep i)) := by
  let w := (sound030.ofPath (p.trans (Path.append _ _))).rows
  let c := socket V B w r.nz
  have step (n : ℕ) := Forest.head_op a.old r.nz w p n
  have path (n : ℕ) : Path IBLP.D (c.rep n) ∧ R (c.rep n) < b := by
    match n with
    | 0 =>
      refine ⟨Path.ofPrefix List.nil_prefix,?_⟩
      rw [←hb];apply proper_lt (sound030.ofPath p) List.nil_prefix
      intro u;have := congrArg List.length u;rw [List.length_append,List.length_append,List.length_nil] at this;have := s.bounds;omega
    | 1 =>
      rw [Link.rep_next,show c.rep 0 = [] from rfl,Link.join_empty]
      refine ⟨p.trans (Path.append _ _),?_⟩
      rw [←hb];apply proper_lt (sound030.ofPath p) (List.prefix_append ..)
      have nz : A ≠ [] := by cases a <;> simp [lead]
      simp [nz]
    | n+2 =>
      change Path IBLP.D ((socket V B w r.nz).rep (n+2)) ∧ _
      unfold c
      rw [←step,←hb]
      exact ⟨p.next _ ((sound030.ofPath p).always _),step_lt (sound030.ofPath p)
        ⟨by intro h;have := congrArg List.length h;rw [List.length_append,List.length_append,List.length_nil] at this;have := s.bounds;omega,_,rfl⟩⟩
  have xz := s.high r.edge
  have xv := W.trans xz e
  obtain ⟨K,d⟩ := combo s r iz
  intro i
  induction i with
  | zero => change Room W C k x v (R []);rw [rank_empty];exact .start (W.weaken xv l)
  | succ i hi =>
    intro D u
    have good : All W D (insert x (I ∪ T)) := (Finset.forall_mem_insert ..).mpr
      ⟨u.1,fun _ ht => u.2 _ (g _ (Finset.mem_insert_of_mem ht)) ((s.push r iz).low l _ ht)⟩
    obtain ⟨f,cf,gf,bf,fx⟩ := reflect_source l (W.weaken e l)
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ r.mem)) xv (Finset.mem_insert_self ..) good
      ((Finset.forall_mem_insert ..).mpr ⟨W.valid xv,o⟩) K
    obtain ⟨s',r',iz'⟩ := d f cf
    rw [Finset.image_insert] at gf bf
    have bx : Below ((I ∪ T).image f) x := fun _ ht => bf _ (Finset.mem_insert_of_mem ht)
    obtain ⟨J,gJ,bJ,sJ⟩ := hi _ (u.after fx bx)
    obtain ⟨py,ry⟩ := path (i+1)
    have eq : c.rep (i+1) = V ++ attach V.length B (c.rep i) := (c.rep_next i).trans (join_eq w r.nz _)
    rw [eq] at py ry
    have arg := fun t ht => Fits.more.mp (gJ t ht)
    have a' : After W k (f z) (T.image f) J (c.rep i) := ⟨(path i).1,
      ⟨sJ,fun _ ht => (Fits.guard.mp (arg _ ht).1).2⟩,fun _ ht _ hw =>
      (arg _ ht).2 _ (Finset.image_mono f Finset.subset_union_right hw)⟩
    have st := ih s' r' iz' a' py ry
    rw [←Finset.union_assoc,←Finset.image_union,←eq] at st
    have all : All W D (insert (f x) ((I ∪ T).image f ∪ J)) := by
      rw [←Finset.insert_union];exact Finset.forall_mem_union.mpr ⟨gf,fun _ ht => (Fits.guard.mp (arg _ ht).1).1⟩
    have low := ((s'.push r' iz').low l)
    rw [←Finset.image_union] at low
    have x' := low _ (Finset.mem_image_of_mem f (Finset.mem_union_right _ r.mem))
    have ev := W.trans x' (W.trans fx (W.weaken xv l))
    have below : Below (insert (f x) ((I ∪ T).image f ∪ J)) v := (Finset.forall_mem_insert ..).mpr
      ⟨W.valid ev,Finset.forall_mem_union.mpr ⟨fun _ ht => (bx _ ht).trans (W.valid xv),bJ⟩⟩
    have mn : ∀ t ∈ insert (f x) ((I ∪ T).image f ∪ J), f x ≤ t := (Finset.forall_mem_insert ..).mpr
      ⟨le_rfl,Finset.forall_mem_union.mpr ⟨fun _ ht => (W.valid (low _ ht)).le,
        fun _ ht => (W.valid (W.trans x' (Fits.guard.mp (arg _ ht).1).2)).le⟩⟩
    obtain ⟨U,gu,bu,su⟩ := st.many ev (Finset.mem_insert_self ..) all below mn 1
    rw [Nat.cast_one,mul_one] at su
    exact ⟨U ∪ {f x},Finset.forall_mem_union.mpr ⟨gu,by simpa using gf _ (Finset.mem_insert_self ..)⟩,
      Finset.forall_mem_union.mpr ⟨fun _ ht => (bu _ ht).trans (W.valid ev),by simpa [Below] using W.valid ev⟩,
      su.add .one (by simpa using bu)⟩

#print axioms site_repeat
end
end OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition

/- GroveArm.lean -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open Nested
open Forest (attach After join_eq tail_step)
open More (body_band Bands)
open scoped Ordinal
noncomputable section
variable {δ : Bands}
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j t u a b h : ℕ} {C : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ}
variable {m P o F H : Key} {d c e i : ℕ}

theorem Layer.graft {y' : X} (w : Layer δ W k q ρ m t u y z T B o) (l : Scale L q ρ)
    (len : o.size = m.size+1) (p : Sub m F) (e : W.edge (ρ m.size) y' z) :
    Layer δ W k q ρ F t u y' z T B o := by
  induction w with
  | init => simp [Nested.blank,Key.size] at len
  | bundle ent valid _ _ _ _ _ =>
    cases ent with
    | global => simp [Nested.blank,Key.size] at len
    | localAt _ r => have := r.len;simp [Key.size,Key.add] at len;unfold Key.size at *;omega
  | tip h _ =>
    cases h with
    | first | pair => simp [Nested.blank,Key.size] at len
    | triple => rw [p.1] at *;exact .tip (.triple _ _ _ (by assumption)) (l.floor e)
  | @knot m P o a b d t u y z B r h _ _ =>
    have := r.len
    cases h with
    | one | two => simp [Key.size,Key.add] at len;unfold Key.size at *;omega
    | three _ _ j =>
      have eq : P.size+1=m.size := by simp [Key.size,Key.add] at len;unfold Key.size;omega
      exact .knot (r.more p) (.three _ _ j) (by rwa [eq]) (l.floor e)
  | add _ c r b ih _ => exact .add (ih len p e) c r b

theorem Layer.split (w : Layer δ W k q ρ m t u y z T B o) (l : Scale L q ρ) (j : Live o P a b) :
    (o = P.add a (u+1) (u+1) ∧ t = a ∧ b = u+1 ∧ Layer δ W k q ρ P a u y z T B o) ∨
    (Live m P a b ∧ W.edge (ρ (P.size+1)) y z) := by
  induction w with
  | init => exact j.not_empty.elim
  | bundle ent valid _ _ e _ _ =>
    cases ent with
    | global => exact j.not_empty.elim
    | localAt _ r =>
      have t := (j.raise r).1
      obtain ⟨d,g⟩ := t
      exact .inr ⟨⟨_,g⟩,l.down g.len e⟩
  | tip h e =>
    cases h with
    | first | pair => exact j.not_empty.elim
    | triple m t u h =>
      rcases j.cases with ⟨rfl,rfl,rfl⟩|g
      · exact .inl ⟨rfl,rfl,rfl,.tip (.triple _ _ _ h) e⟩
      exact g.not_empty.elim
  | knot r g e w =>
    cases g with
    | one | two =>
      have t := j.raise r
      exact .inr ⟨t.1,l.down (Nat.succ_le_succ t.2) e⟩
    | three _ _ h =>
      rcases j.cases with ⟨rfl,rfl,rfl⟩|g
      · exact .inl ⟨rfl,rfl,rfl,.knot (Sub.refl _) (.three _ _ h) e w⟩
      have t := g.raise r
      exact .inr ⟨t.1,l.down (Nat.succ_le_succ t.2) e⟩
  | add _ c r b ih _ =>
    rcases ih j with ⟨g,rfl,f,w⟩|g
    · exact .inl ⟨g,rfl,f,.add w c r b⟩
    exact .inr g

inductive Arm (δ : Bands) (W : Static L ((· < ·) : X → X → Prop)) (k q : ℕ) (ρ : ℕ → ℕ) (P : Key) (a u : ℕ) (z : X) :
    Key → ℕ → X → Finset X → Diagram → Prop
  | root {y : X} {S : Finset X} {B : Diagram} : a ≤ u →
      Layer δ W k q ρ P a u y z S B (P.add a (u+1) (u+1)) → Arm δ W k q ρ P a u z (P.add a (u+1) (u+1)) (u+1) z S B
  | next {m o : Key} {y v : X} {t : ℕ} {S T : Finset X} {B A : Diagram} : Arm δ W k q ρ P a u z m t y S B →
      Layer δ W k q ρ m t (u+B.length) y v T A o → Below S v → W.edge (ρ (P.size+1)) y v →
      Arm δ W k q ρ P a u z o (u+B.length+1) v (S ∪ T) (B ++ A)

theorem Arm.mem (r : Arm δ W k q ρ P a u z m t y S B) : z ∈ S := by
  induction r with
  | root _ w => exact w.mem
  | next _ _ _ _ ih => exact Finset.mem_union_left _ ih

theorem Arm.high (r : Arm δ W k q ρ P a u z m t y S B) (e : W.edge (ρ (P.size+1)) y v) : W.edge (ρ (P.size+1)) z v := by
  induction r with
  | root => exact e
  | next _ _ _ g ih => exact ih (W.trans g e)

theorem Arm.range (w : Arm δ W k q ρ P a u z m t y S B) : a ≤ u ∧ u < t ∧ t ≤ u+B.length := by
  induction w with
  | root l w => have := List.length_pos_iff.mpr w.nz;omega
  | next _ w _ _ ih => have := List.length_pos_iff.mpr w.nz;rw [List.length_append];omega

theorem Seat.split (s : Seat δ W k q ρ x m t y I V) (l : Scale L q ρ) (j : Live m P a b) :
    ∃ U B z T, V = U ++ B ∧ b = U.length+1 ∧ Arm δ W k q ρ P a U.length z m t y T B ∧ T ⊆ I := by
  induction s with
  | base => exact j.not_empty.elim
  | @push m o t y v S T V B s w g ih =>
    rcases w.split l j with ⟨rfl,rfl,rfl,w'⟩|⟨j',e⟩
    · exact ⟨V,B,v,T,rfl,rfl,.root s.bounds.2.1 w',Finset.subset_union_right⟩
    obtain ⟨U,A,z,J,rfl,b',r,i⟩ := ih j'
    rw [List.length_append] at w ⊢
    rw [List.append_assoc]
    exact ⟨U,A ++ B,z,J ∪ T,rfl,b',.next r w (fun _ hj => g _ (i hj)) e,Finset.union_subset_union i le_rfl⟩

theorem Arm.put (r : Arm δ W k q ρ P a u z o t y S B) (s : Seat δ W k q ρ x m a v I V)
    (l : Scale L q ρ) (len : V.length = u) (p : Sub P m) (e : W.edge (ρ P.size) v z) (b : Below I z) :
    Seat δ W k q ρ x o t y (I ∪ S) (V ++ B) := by
  subst u
  induction r with
  | root _ w => exact s.push (w.graft l rfl p e) b
  | next r w g _ ih =>
    rw [←List.append_assoc,←Finset.union_assoc,←List.length_append] at *
    exact ih.push w (Finset.forall_mem_union.mpr ⟨fun _ hj => (b _ hj).trans (g _ r.mem),g⟩)

theorem Arm.move {f : ℕ → ℕ} {n : ℕ} (r : Arm δ W k q ρ P a u z m t y S B)
    (l : Lift f u n) (p : Safe (Clear f) P) (j : P.move f = P) (lo : f a ≤ u+n) :
    Arm δ W k q ρ P (f a) (u+n) z (m.move f) (f t) y S (B.map (pushLine f)) ∧ Safe (Clear f) m := by
  induction r with
  | root a' w =>
    obtain ⟨c,s⟩ := w.move l p
    rw [Key.move_add,j,l.next] at c ⊢
    exact ⟨.root lo c,s⟩
  | @next m o y v t S T B A r w b e ih =>
    have l' : Lift f (u+B.length) n := ⟨l.zero,l.one,l.mono,fun i hi => l.high _ (by omega)⟩
    obtain ⟨c,s⟩ := w.move l' ih.2
    rw [List.map_append,l'.next,show u+B.length+n=u+n+B.length by omega] at *
    exact ⟨by simpa only [List.length_map] using Arm.next ih.1 (by simpa only [List.length_map] using c) b e,s⟩

#print axioms Seat.split
#print axioms Arm.move

open StepUp (RowOK)
theorem Layer.band (w : Layer δ W k q ρ m t u y z T B o) (lo : b ≤ u+1) (g : Safe (CleanAt a b) m)
    (p : 0 < t) (l : b ≤ t ∨ o.size = m.size+1) (len : V.length = u)
    (path : Path IBLP.D (V ++ B)) : Safe (CleanAt a b) o ∧ ∀ r ∈ B, RowOK a b r := by
  induction w generalizing V with
  | init => omega
  | bundle ent valid _ _ _ _ _ =>
    cases ent with
    | global => omega
    | localAt _ r =>
      have low := l.resolve_right (by have := r.len;simp only [Key.size,Key.add,List.length_cons] at *;omega)
      exact ⟨(g.sub r.tail).add _ _ (.inr lo),body_band low len valid.1 path⟩
  | tip h _ =>
    cases h with
    | first => omega
    | pair =>
      refine ⟨g,?_⟩
      simp only [List.forall_mem_singleton]
      exact ⟨by simp,fun _ => g.1⟩
    | triple =>
      refine ⟨Safe.add (m:=⟨_,[]⟩) ⟨g.1,by simp⟩ _ _ (.inr lo),?_⟩
      simp only [lead,List.forall_mem_singleton]
      exact ⟨by simp,fun _ => g.1⟩
  | knot r h _ _ =>
    cases h with
    | one =>
      refine ⟨(g.sub r.tail).add _ _ (.inr lo),?_⟩
      simp only [List.forall_mem_singleton];exact StepUp.row_three ..
    | two =>
      have h := l.resolve_right (by have := r.len;simp only [Key.size,Key.add,List.length_cons] at *;omega)
      refine ⟨g.sub r,?_⟩
      simp only [List.forall_mem_singleton];exact ⟨by simp,fun _ => .inr h⟩
    | three =>
      refine ⟨(g.sub r).add _ _ (.inr lo),?_⟩
      simp only [List.forall_mem_singleton];exact ⟨by simp,fun _ => g.use r⟩
  | @add m o d t u y z v S T J B A Y r w _ mY i j =>
    rw [←List.append_assoc] at path
    obtain ⟨gg,ok⟩ := i lo g p l len (path.trans (Path.append _ _))
    have eq : (V ++ B).length = u+B.length := by rw [List.length_append,len]
    rw [←eq] at path ⊢
    have pre : Path IBLP.D (V ++ B ++ A) := by
      rw [attach,←List.append_assoc] at path;exact path.trans (Path.append _ _)
    have aok := (j (by omega) gg (by omega) (.inl lo) eq pre).2
    refine ⟨gg,List.forall_mem_append.mpr ⟨ok,?_⟩⟩
    intro e he
    exact (decoration mY.1 (sound030.ofPath pre).rows w.nz (by omega) e he).elim (aok e) id

theorem Arm.band (w : Arm δ W k q ρ P a u z m t y S B) (ha : Low P a) (len : V.length = u)
    (path : Path IBLP.D (V ++ B)) : Safe (CleanAt a (u+1)) m ∧ ∀ r ∈ B, RowOK a (u+1) r := by
  induction w with
  | root _ w =>
    exact w.band le_rfl ⟨.inl ha.1,fun _ hs => .inl (ha.2 _ hs).2.2⟩ (by have := ha.1;omega) (.inr rfl) len path
  | next r w _ _ i =>
    rw [←List.append_assoc] at path
    obtain ⟨g,b⟩ := i (path.trans (Path.append _ _))
    have p := r.range
    have a := w.band (by omega) g (by omega) (.inl p.2.1) (by rw [List.length_append,len]) path
    exact ⟨a.1,List.forall_mem_append.mpr ⟨b,a.2⟩⟩

#print axioms Arm.band
end
end OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition

/- GroveControl.lean -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open Nested
open Forest (attach After join_eq tail_step)
open More (Bands)
open scoped Ordinal
noncomputable section
variable {δ : Bands}
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j t u a b h : ℕ} {C : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ}
variable {m P o F H : Key} {d c e i : ℕ}
variable {β : Ordinal.{0}}

theorem Seat.close (s : Seat δ W k q ρ x m t y I V) (ih : Prior δ W k q ρ β)
    (e : W.edge k y v) (b : Below I v) (p : Path IBLP.D V) (lt : R V < β) :
    Strong W (insert x (I ∪ {v})) (R V) := by
  cases s with
  | base _ c _ => exact c.mono (Finset.insert_subset_insert _ Finset.subset_union_left)
  | @push m o t y z S T V B s w l =>
    rename_i z o
    have a : After W k z T {v} [] := by
      refine ⟨Path.ofPrefix List.nil_prefix,⟨?_,by simpa using e⟩,?_⟩
      · rw [rank_empty,zero_add];exact .one
      simp only [Finset.mem_singleton,forall_eq];exact fun _ ht => b _ (Finset.mem_union_right _ ht)
    rw [Finset.union_assoc]
    simpa only [attach,List.map_nil,List.append_nil] using ih s w l a (by simpa [attach] using p) (by simpa [attach] using lt)

theorem Seat.pay (s : Seat δ W k q ρ x m t y I V) (ih : Prior δ W k q ρ β) (l : L k q)
    (e : W.edge q y v) (g : All W C (insert x I)) (b : Below (insert x I) v)
    (p : Path IBLP.D V) (lt : R V < β) :
    ∃ J, All W C J ∧ Below J v ∧ Strong W J (R V) := by
  obtain ⟨K,d⟩ := s.support
  obtain ⟨f,c,gf,bf,t⟩ := reflect e s.mem g b (insert k K)
  have w := d f (c.restrict (Finset.subset_insert ..) le_rfl)
  rw [Finset.image_insert] at gf bf
  have pay := w.close ih (t _ (Finset.mem_insert_self ..) l) (fun _ ht => bf _ (Finset.mem_insert_of_mem ht)) p lt
  rw [←Finset.insert_union] at pay
  exact ⟨_,Finset.forall_mem_union.mpr ⟨gf,by simpa using g _ s.mem⟩,
    Finset.forall_mem_union.mpr ⟨fun _ ht => (bf _ ht).trans (W.valid e),by simpa using W.valid e⟩,pay⟩

/-- Reflect the entire open prefix at the supplier z. The lower edge
from the image of the last vertex y to z is precisely the next graft. -/
theorem Arm.cost (ih : Prior δ W k q ρ β) (l : L k q) (u : Scale L q ρ)
    (r : Arm δ W k q ρ P a V.length z m t y S B) (rh : 1 < P.h) (ha : Low P a)
    (s : Seat δ W k q ρ x m t y I (V ++ B)) (sub : S ⊆ I) (live : Live m P a (V.length+1))
    (e : W.edge (ρ (P.size+1)) y v) (g : All W C (insert x I)) (b : Below (insert x I) v)
    (n : ℕ) (p : Path IBLP.D (BranchCheck.blocks V B a t n)) (lt : R (BranchCheck.blocks V B a t n) < β) :
    ∃ J, All W C J ∧ Below J v ∧ Strong W J (R (BranchCheck.blocks V B a t n)) := by
  induction n generalizing V B a t x I m with
  | zero => exact s.pay ih l (u.floor e) g b p lt
  | succ n rec =>
    obtain ⟨K,d⟩ := s.support
    have up := u.up (Nat.lt_succ_self P.size)
    obtain ⟨f,c,gf,bf,link⟩ := reflect_source up (W.weaken e up) s.mem (r.high e)
      (Finset.mem_insert_of_mem (sub r.mem)) g b K
    have site := d f c
    rw [Finset.image_insert] at gf bf
    let F := BranchCheck.move V B a t
    obtain ⟨av,vt,tb⟩ := r.range
    have ah := ha.1
    have lf : Lift F V.length B.length := by
      constructor
      · exact if_pos (by omega)
      · exact if_pos (by omega)
      · intro i j ij;unfold F BranchCheck.move;split_ifs <;> omega
      · intro i hi;unfold F BranchCheck.move;split_ifs <;> omega
    have fa : F a = t := by unfold F BranchCheck.move;split_ifs <;> omega
    have cl (i : ℕ) (hi : i < a) : Clear F i := by intro j hj;unfold F BranchCheck.move;split_ifs <;> omega
    have safe : Safe (Clear F) P := ⟨cl _ ah,fun _ hs => cl _ (ha.2 _ hs).2.2⟩
    have key : P.move F = P := by
      apply Key.fixed (t:=a-1)
      · rwa [Nat.sub_add_cancel (by omega)]
      exact fun i hi => if_pos (by omega)
    have r' := (r.move lf safe key (fa.trans_le tb)).1
    rw [fa,lf.high _ vt,←List.length_append] at r'
    have site' := r'.put site u rfl live.tail link (fun _ ht => bf _ (Finset.mem_insert_of_mem ht))
    have live' : Live (m.move F) P t ((V++B).length+1) := by
      obtain ⟨j,lj⟩ := live
      have new := lj.move F
      rw [key,fa,lf.next,←List.length_append] at new
      exact ⟨_,new⟩
    have low : Low P t := by
      refine ⟨by omega,fun i hi => ?_⟩
      have := ha.2 i hi;omega
    have all : All W C (insert (f x) (I.image f ∪ S)) := by
      rw [←Finset.insert_union]
      exact Finset.forall_mem_union.mpr ⟨gf,fun _ ht => g _ (Finset.mem_insert_of_mem (sub ht))⟩
    have below : Below (insert (f x) (I.image f ∪ S)) v := by
      rw [←Finset.insert_union]
      exact Finset.forall_mem_union.mpr ⟨fun _ ht => (bf _ ht).trans (W.valid (r.high e)),
        fun _ ht => b _ (Finset.mem_insert_of_mem (sub ht))⟩
    rw [BranchCheck.blocks] at p lt ⊢
    exact rec r' low site' Finset.subset_union_right live' all below p lt

#print axioms Arm.cost

theorem local_bound (ih : Prior δ W k q ρ β) (l : L k q) (u : Scale L q ρ)
    (s : Seat δ W k q ρ x m t y I V) (use : Use m P a b d) (g₀ : Local P a b d t V.length o B)
    (e : W.edge (ρ (P.size+1)) y v) (o' : Below I v) (p : Path IBLP.D (V ++ B)) (hb : R (V ++ B) = β) :
    Strong W (insert x (I ∪ {v})) β := by
  obtain ⟨good₀,ha,ab,bd,dt⟩ := s.bounds.2.2.use use
  have ph : 1 < P.h := by rw [use.base];exact good₀.1
  obtain ⟨K,d₀⟩ := s.support
  have mv : v ∈ insert x (I ∪ {v}) := by simp
  have sub : insert x I ⊆ insert x (I ∪ {v}) := Finset.insert_subset_insert _ Finset.subset_union_left
  rw [Strong]
  refine ⟨insert (ρ (P.size+1)) K,fun f c C g price hb' => ?_⟩
  have s' := d₀ f (c.restrict (Finset.subset_insert ..) sub)
  have e' := c.keep (ρ (P.size+1)) (by simp) _ (sub s.mem) _ mv e
  have good : All W C ((insert x I).image f) := fun _ ht => g _ (Finset.image_mono f sub ht)
  have below : Below ((insert x I).image f) (f v) := by
    intro w hw
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
    apply c.inc _ (sub hj) _ mv
    rcases Finset.mem_insert.mp hj with rfl|r
    · exact W.valid (s.high (u.floor e))
    exact o' _ r
  rw [Finset.image_insert] at good below
  rw [←hb,expand_lim (sound030.ofPath p) (g₀.active_pos (by omega)),Ordinal.lt_iSup_iff] at hb'
  obtain ⟨n,hn⟩ := hb'
  have pn := p.next (n+2) ((sound030.ofPath p).always _)
  have rn := (step_lt (sound030.ofPath p) (Y:=op _ (n+2)) ⟨by cases g₀ <;> simp,_,rfl⟩).trans_eq hb
  obtain ⟨U,A,z,T,rfl,eq,r,j⟩ := s'.split u (show Live m P a b from ⟨_,use⟩)
  have ok' := (r.band ha rfl (p.trans (Path.append _ _))).2
  rw [g₀.step eq r.range.1 bd dt s'.bounds.2.1 p ok' n] at pn rn hn
  obtain ⟨J,gJ,bJ,cost⟩ := r.cost ih l u ph ha s' j (eq ▸ (show Live m P a b from ⟨_,use⟩)) e' good below (n+1) pn rn
  have fv := Finset.mem_image_of_mem f mv
  exact ⟨_,⟨_,fv,le_rfl⟩,g _ fv,J,gJ,bJ,cost.down hn.le⟩

#print axioms local_bound
end
end OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition

/- GroveBudget.lean -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open More (Trail ValidTail body body_len bare_len pin_hi Bands Entry ScalePair index_point)
open scoped Ordinal
noncomputable section
variable {δ : Bands}
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j t u a b h : ℕ} {C : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ}
variable {m P o F H : Key} {d c : ℕ}
variable {β i : Ordinal.{0}} {D : Trail}

def Carry (δ : Bands) (W : Static L ((· < ·) : X → X → Prop)) (k q : ℕ) (ρ : ℕ → ℕ)
    (C : Env X) (x z : X) (m : Key) (t : ℕ) (V : Diagram) :=
  ∃ T y, Seat δ W k q ρ x m t y T V ∧ Below T z ∧ W.edge δ.base y z ∧ All W C (insert x T)

variable (r : ScalePair L q ρ δ) (idx : Index W δ.high z J i) (gz : All W C (Insert.insert z J))
include r idx gz

theorem Carry.more (s : Carry δ W k q ρ C x z m t V)
    (g : Global m t V.length o B ∨ ∃ P a b d, Use m P a b d ∧ Local P a b d t V.length o B) :
    Carry δ W k q ρ C x z o (V.length+1) (V ++ B) := by
  obtain ⟨T,y,s,b,p,all⟩ := s
  obtain ⟨_,_,e⟩ := index_point idx
  obtain ⟨a,ga,az⟩ := send e r.rise (C:=(C.guard δ.base y).more T)
    (Fits.more.mpr ⟨Fits.guard.mpr ⟨gz _ (Finset.mem_insert_self ..),p⟩,b⟩)
  obtain ⟨l,ia⟩ := Fits.more.mp ga
  obtain ⟨gc,ya⟩ := Fits.guard.mp l
  have yq := r.low.floor (W.weaken ya (r.below 0))
  have f : Layer δ W k q ρ m t V.length y a {a} B o := by
    rcases g with h|⟨P,b,c,d,use,loc⟩
    · exact .tip h yq
    exact .knot use loc (W.weaken ya (r.below _)) yq
  refine ⟨_,_,s.push f ia,Finset.forall_mem_union.mpr ⟨b,by simpa using W.valid az⟩,az,?_⟩
  rw [←Finset.insert_union];exact Finset.forall_mem_union.mpr ⟨all,by simpa⟩

theorem Carry.insert (s : Carry δ W k q ρ C x z m t V) (ent : Entry m t a b V.length o) (v : ValidTail D) (ne : D ≠ []) (ji : More.mass D < i) :
    Carry δ W k q ρ C x z o (V.length+1) (V ++ body a b V.length D) := by
  obtain ⟨T,y,s,b,p,all⟩ := s
  let E := (C.guard δ.base y).more T
  have g : All W E (Insert.insert z J) := by
    intro w hw
    refine Fits.more.mpr ⟨Fits.guard.mpr ⟨gz _ hw,?_⟩,?_⟩
    · rcases Finset.mem_insert.mp hw with rfl|h
      · exact p
      exact W.trans p (W.weaken (idx.2 _ h) r.rise)
    rcases Finset.mem_insert.mp hw with rfl|h
    · exact b
    exact fun _ ht => (b _ ht).trans (W.valid (idx.2 _ h))
  obtain ⟨u,K,gu,uz,kz,iu⟩ := idx.reduce r.rise g ⟨More.mass D,ji⟩
  have s₀ := Fits.more.mp (gu _ (Finset.mem_insert_self ..))
  have yu := (Fits.guard.mp s₀.1).2
  have st := s.push (.bundle ent ⟨v,ne⟩ yu iu (W.weaken yu (r.below _))
    (r.low.floor (W.weaken yu (r.below 0))) r.top) s₀.2
  refine ⟨_,_,st,Finset.forall_mem_union.mpr ⟨b,(Finset.forall_mem_insert ..).mpr ⟨W.valid uz,kz⟩⟩,uz,?_⟩
  rw [←Finset.insert_union]
  exact Finset.forall_mem_union.mpr ⟨all,fun _ h => (Fits.guard.mp (Fits.more.mp (gu _ h)).1).1⟩

theorem Carry.start (s : Carry δ W k q ρ C x z m t V) (ent : Entry m t a b V.length o)
    (v : ValidTail D) (lt : More.mass D < i) :
    Carry δ W k q ρ C x z o (V.length+1) (V ++ body a b V.length D) := by
  by_cases ne : D = []
  · subst D
    cases ent with
    | global => exact s.more r idx gz (.inl (.first _))
    | localAt _ use => exact s.more r idx gz (.inr ⟨_,_,_,_,use,.one _⟩)
  exact s.insert r idx gz ent v ne lt

theorem Carry.duo (s : Carry δ W k q ρ C x z o (u+1) V) (ent : Entry m t a b u o)
    (len : V.length+1=More.pin u D) :
    ∃ E : Key, Carry δ W k q ρ C x z (E.add (More.pin u D) (More.pin u D+1) (More.pin u D+1)) (More.pin u D+1)
      (V ++ More.duo a b u (More.pin u D)) := by
  have h : u+1 < More.pin u D := pin_hi _ _
  cases ent with
  | global =>
    have s₁ := s.more r idx gz (.inl (.pair _ _ (by omega)))
    rw [len] at s₁
    have s₂ := s₁.more r idx gz (.inl (.triple _ _ _ h))
    simp only [List.length_append,List.length_singleton,len,List.append_assoc,List.singleton_append] at s₂
    exact ⟨_,s₂⟩
  | @localAt M P a b _ use =>
    have s₁ := s.more r idx gz (.inr ⟨P,a,_,u+1,Sub.refl _,.two _ _⟩)
    rw [len] at s₁
    have s₂ := s₁.more r idx gz (.inr ⟨P,a,_,u+1,Sub.refl _,.three _ _ h⟩)
    simp only [List.length_append,List.length_singleton,len,List.append_assoc,List.singleton_append] at s₂
    exact ⟨_,s₂⟩

theorem Carry.bare (s : Carry δ W k q ρ C x z m t V) (l : V.length=u) (ent : Entry m t a b u o) (v : ValidTail D) (lt : More.mass D < i) :
    ∃ E : Key, Carry δ W k q ρ C x z (E.add (More.pin u D) (More.pin u D+1) (More.pin u D+1)) (More.pin u D+1)
      (V ++ More.bare a b u D) := by
  subst u
  have h := s.start r idx gz ent v lt
  have len : (V ++ body a b V.length D).length + 1 = More.pin V.length D := by rw [List.length_append,body_len];rfl
  have g := h.duo r idx gz ent len
  rw [List.append_assoc] at g
  exact g

theorem Carry.runs (s : Carry δ W k q ρ C x z (m.add c (c+1) (c+1)) (c+1) V)
    (l : V.length=c+1) (v : ValidTail D) (lt : More.mass D < i) (N : ℕ) : ∃ o t, Carry δ W k q ρ C x z o t (V ++ More.stream D c N) := by
  induction N generalizing m V c with
  | zero => rw [More.stream,List.append_nil];exact ⟨_,_,s⟩
  | succ N ih =>
    obtain ⟨E,h⟩ := s.bare r idx gz l (.localAt _ (Sub.refl _)) v lt
    rw [More.stream,←List.append_assoc]
    exact ih h (by rw [List.length_append,bare_len];unfold More.pin;omega)

#print axioms Carry.insert
#print axioms Carry.bare
#print axioms Carry.runs
end
end OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition

/- GroveStep.lean -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open More (Trail ValidTail body bare_len bundle_op Bands Entry ScalePair)
open scoped Ordinal
noncomputable section
variable {δ : Bands}
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j t u a b h : ℕ} {C : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ}
variable {m P o F H : Key} {d c : ℕ}
variable {β i : Ordinal.{0}} {D : Trail}

theorem Carry.child (r : ScalePair L q ρ δ) (idx : Index W δ.high z J (More.mass D)) (gz : All W C (Insert.insert z J))
    (s : Carry δ W k q ρ C x z m t V) (ent : Entry m t a b V.length o)
    (ab : a<b) (bu : b≤V.length) (val : ValidTail D ∧ D ≠ [])
    (p : Path IBLP.D (V ++ body a b V.length D)) (n : ℕ) :
    ∃ o t, Carry δ W k q ρ C x z o t (op (V ++ body a b V.length D) (n+2)) := by
  obtain ⟨valid,ne⟩ := val
  cases D with
  | nil => contradiction
  | cons Y D =>
    have vd : ValidTail D := fun _ h => valid _ (List.mem_cons_of_mem _ h)
    by_cases ny : Y = []
    · subst Y
      have lt : More.mass D < More.mass ([]::D) := by rw [More.mass,rank_empty,opow_zero];exact Order.lt_succ _
      rw [bundle_op rfl ab bu vd p]
      obtain ⟨_,d⟩ := s.bare r idx gz rfl ent vd lt
      exact d.runs r idx gz (by rw [List.length_append,bare_len];unfold More.pin;omega) vd lt (n+1)
    have py := valid _ (List.mem_cons_self ..)
    obtain ⟨_,N,en⟩ := More.decorated_step rfl ab bu py ny p n
    rw [en]
    refine ⟨_,_,s.start r idx gz ent ?_ ?_⟩
    · intro T h
      rcases List.mem_append.mp h with h|h
      · obtain rfl := (List.mem_replicate.mp h).2
        exact py.next _ ((sound030.ofPath py).always _)
      exact vd _ h
    rw [More.mass_repeat,More.mass]
    exact (add_lt_add_iff_left _).mpr (opow_mul_lt_opow (natCast_lt_omega0 _) (step_lt (sound030.ofPath py) ⟨ny,_,rfl⟩))

#print axioms Carry.child
end
end OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition

/- GroveCharge.lean -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open More (Trail ValidTail body body_len span_pos Bands Entry ScalePair index_point)
open scoped Ordinal
noncomputable section
variable {δ : Bands}
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j t u a b h : ℕ} {C : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ}
variable {m P o F H : Key} {d c : ℕ}
variable {β : Ordinal.{0}} {D : Trail}

theorem bundle_bound (r : ScalePair L q ρ δ) (l : L k q) (ih : Prior δ W k q ρ β)
    (s : Seat δ W k q ρ x m t y S V) (ent : Entry m t a b V.length o)
    (val : ValidTail D ∧ D ≠ [])
    (below : Below S z) (h : W.edge δ.base y z) (idx : Index W δ.high z J (More.mass D))
    (p : Path IBLP.D (V ++ body a b V.length D)) (hb : R (V ++ body a b V.length D) = β) :
    Strong W (insert x (S ∪ insert z J)) β := by
  have range : a < b ∧ b ≤ V.length := by
    cases ent with
    | global => exact ⟨Nat.zero_lt_one,s.bounds.1⟩
    | localAt _ use => exact ⟨(s.bounds.2.2.use use).2.2.1,s.bounds.2.1⟩
  obtain ⟨K,ks⟩ := s.support
  have sub : insert x S ⊆ insert x (S ∪ insert z J) := Finset.insert_subset_insert _ Finset.subset_union_left
  have mz : z ∈ insert x (S ∪ insert z J) := by simp
  have ji : insert z J ⊆ insert x (S ∪ insert z J) := Finset.subset_union_right.trans (Finset.subset_insert ..)
  obtain ⟨A,ia⟩ := idx.support
  rw [Strong]
  refine ⟨insert δ.base (A ∪ K),fun f c C g price ha => ?_⟩
  have site := ks f (c.restrict (Finset.subset_union_right.trans (Finset.subset_insert ..)) sub)
  have hf := c.keep δ.base (by simp) _ (sub s.mem) _ mz h
  have ef := ia f (c.restrict (Finset.subset_union_left.trans (Finset.subset_insert ..)) ji)
  have bf : Below (S.image f) (f z) := by
    intro w hw
    obtain ⟨w,hw₀,rfl⟩ := Finset.mem_image.mp hw
    exact c.inc _ (sub (Finset.mem_insert_of_mem hw₀)) _ mz (below _ hw₀)
  have gf : All W C ((insert x S).image f) := fun _ ht => g _ (Finset.image_mono f sub ht)
  rw [Finset.image_insert] at gf
  have carry : Carry δ W k q ρ C (f x) (f z) m t V := ⟨_,_,site,bf,hf,gf⟩
  have gz : All W C ((insert z J).image f) := fun _ ht => g _ (Finset.image_mono f ji ht)
  rw [Finset.image_insert] at gz
  have sp := sound030.ofPath p
  rw [←hb,expand_lim sp (More.active_pos rfl range.1 range.2 val.1 val.2 p),Ordinal.lt_iSup_iff] at ha
  obtain ⟨N,hn⟩ := ha
  have pn := p.next (N+2) (sp.always _)
  have lt := (step_lt sp (Y:=op _ (N+2)) ⟨by exact List.ne_nil_of_length_pos (by rw [List.length_append,body_len];have := span_pos D;omega),_,rfl⟩).trans_eq hb
  obtain ⟨_,_,T,w,seat,bw,ew,gw⟩ := carry.child r ef gz ent range.1 range.2 val p N
  have wq := r.low.floor (W.weaken ew (r.below 0))
  have cost := seat.close ih (W.weaken wq l) bw pn lt
  rw [←Finset.insert_union] at cost
  obtain ⟨v,hv,ev'⟩ := index_point ef
  have ev := W.valid ev'
  have fv := Finset.image_mono f ji (show v ∈ (insert z J).image f by rw [Finset.image_insert];exact Finset.mem_insert_of_mem hv)
  exact ⟨_,⟨_,fv,le_rfl⟩,g _ fv,_,Finset.forall_mem_union.mpr ⟨gw,by simpa using gz _ (Finset.mem_insert_self ..)⟩,
    Finset.forall_mem_union.mpr ⟨(Finset.forall_mem_insert ..).mpr
      ⟨(W.valid (seat.high wq)).trans ev,fun _ ht => (bw _ ht).trans ev⟩,by simpa using ev⟩,cost.down hn.le⟩

#print axioms bundle_bound
end
end OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition

/- GroveCost.lean -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open Nested
open Forest (attach After join_eq tail_step)
open More (Bands ScalePair)
open scoped Ordinal
noncomputable section
variable {δ : Bands}
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j t u a h : ℕ} {ρ : ℕ → ℕ} {C : Env X} {V B Y A : Diagram} {m o d e₀ : Key}
variable {b : Ordinal.{0}} {D : Env X}
theorem tail_bound (s : Seat δ W k q ρ x m t y I V) (r : Layer δ W k q ρ m t V.length y z T B o)
    (iz : Below I z) (a : After W k z T J Y) (l : L k q) (ih : Prior δ W k q ρ b)
    (p : Path IBLP.D (V ++ attach V.length B Y)) (hb : R (V ++ attach V.length B Y) = b) (ny : Y ≠ []) :
    Strong W (insert x (I ∪ (T ∪ J))) b := by
  obtain ⟨K,d⟩ := combo s r iz
  obtain ⟨M,m⟩ := a.support r.mem
  rw [Strong]
  refine ⟨K ∪ M,fun f c C g u hu => ?_⟩
  have it : insert x (I ∪ T) ⊆ insert x (I ∪ (T ∪ J)) := Finset.insert_subset_insert _
    (Finset.union_subset_union le_rfl Finset.subset_union_left)
  obtain ⟨s',r',iz'⟩ := d f (c.restrict Finset.subset_union_left it)
  have a' := m f (c.restrict Finset.subset_union_right (Finset.subset_union_right.trans (Finset.subset_insert ..)))
  rw [Finset.image_insert,Finset.image_union,Finset.image_union] at g ⊢
  have gj : J.image f ⊆ insert (f x) (I.image f ∪ (T.image f ∪ J.image f)) :=
    Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_insert ..))
  have st := sound030.ofPath p
  rw [←hb,expand_lim st (tail_step r.nz a.1 ny p 0).1,Ordinal.lt_iSup_iff] at hu
  obtain ⟨n,hn⟩ := hu
  have sy := sound030.ofPath a.1
  have lt := step_lt sy (Y:=op Y (n+2)) ⟨ny,_,rfl⟩
  have good : All W ((C.guard k (f z)).more (T.image f)) (J.image f) := fun _ ht =>
    Fits.more.mpr ⟨Fits.guard.mpr ⟨g _ (gj ht),a'.2.1.2 _ ht⟩,a'.2.2 _ ht⟩
  obtain ⟨v,⟨y,hy,vy⟩,gv,U,pU,bu,sU⟩ := a'.2.1.1.step good (Order.succ_lt_succ lt)
  obtain ⟨gz,tv⟩ := Fits.more.mp gv
  obtain ⟨gc,zv⟩ := Fits.guard.mp gz
  have arg := fun t ht => Fits.more.mp (pU t ht)
  have aU : After W k (f z) (T.image f) U (op Y (n+2)) :=
    ⟨a.1.next _ (sy.always _),⟨sU,fun _ ht => (Fits.guard.mp (arg _ ht).1).2⟩,fun _ ht => (arg _ ht).2⟩
  have pn := p.next (n+2) (st.always _)
  have lt' := (step_lt st (Y:=op _ (n+2)) ⟨by simp [attach,r.nz],_,rfl⟩).trans_eq hb
  obtain ⟨j,eq⟩ := (tail_step r.nz a.1 ny p n).2
  rw [eq] at pn lt' hn
  have all : All W C (insert (f x) (I.image f ∪ (T.image f ∪ U))) := by
    simp only [All,Finset.forall_mem_insert,Finset.forall_mem_union] at g ⊢
    exact ⟨g.1,g.2.1,g.2.2.1,fun _ ht => (Fits.guard.mp (arg _ ht).1).1⟩
  obtain ⟨A,ga,ba,sa⟩ := replicate_tree s' r' iz' aU l ih all zv
    (Finset.forall_mem_union.mpr ⟨tv,bu⟩) j pn lt'
  exact ⟨v,⟨_,gj hy,vy⟩,gc,A,ga,ba,sa.down hn.le⟩

theorem child_bound (s : Seat δ W k q ρ x m t y I V) (r : Layer δ W k q ρ m t V.length y z T B o)
    (iz : Below I z) (l : L k q) (ih : Prior δ W k q ρ b)
    (a : Global o (V.length+1) (V ++ B).length d A) (e : W.edge q z v) (o : Below (I ∪ T) v)
    (p : Path IBLP.D (V ++ B ++ A)) (hb : R (V ++ B ++ A) = b) :
    Strong W (insert x ((I ∪ T) ∪ {v})) b := by
  obtain ⟨K,d⟩ := combo s r iz
  rw [Strong]
  refine ⟨insert q K,fun f c C g u hu => ?_⟩
  let S := insert x (I ∪ T ∪ {v})
  have i : insert x (I ∪ T) ⊆ S := Finset.insert_subset_insert _ Finset.subset_union_left
  have mv : v ∈ S := by simp [S]
  have mz := i (Finset.mem_insert_of_mem (Finset.mem_union_right _ r.mem))
  obtain ⟨s',r',iz'⟩ := d f (c.restrict (Finset.subset_insert ..) i)
  have e' := c.keep q (by simp) _ mz _ mv e
  have o' : Below (I.image f ∪ T.image f) (f v) := by
    rw [←Finset.image_union]
    intro w hw
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
    exact c.inc _ (i (Finset.mem_insert_of_mem hj)) _ mv (o _ hj)
  have g' : All W C (insert (f x) (I.image f ∪ T.image f)) := by
    rw [←Finset.image_union,←Finset.image_insert]
    exact fun _ ht => g _ (Finset.image_mono f i ht)
  rw [←hb,expand_lim (sound030.ofPath p) (Forest.head_pos a.old),Ordinal.lt_iSup_iff] at hu
  obtain ⟨n,hn⟩ := hu
  rw [Forest.head_op a.old r.nz (sound030.ofPath (p.trans (Path.append _ _))).rows p] at hn
  obtain ⟨U,gu,bu,su⟩ := site_repeat s' r' iz' l ih g' a e' o' p hb (n+2) C
    ⟨g' _ (Finset.mem_insert_self ..),fun _ h _ => h⟩
  have fv := Finset.mem_image_of_mem f mv
  exact ⟨_,⟨_,fv,le_rfl⟩,g _ fv,U,gu,bu,su.down (hn.trans (Order.lt_succ _)).le⟩

#print axioms child_bound

theorem tree_cost (r₀ : ScalePair L q ρ δ) (pay : Pays W k epsilon) (l : L k q) (s : Seat δ W k q ρ x m t y I V)
    (r : Layer δ W k q ρ m t V.length y z T B o) (iz : Below I z) (a : After W k z T J Y)
    (p : Path IBLP.D (V ++ attach V.length B Y)) :
    Strong W (insert x (I ∪ (T ∪ J))) (R (V ++ attach V.length B Y)) := by
  induction hb : R (V ++ attach V.length B Y) using WellFoundedLT.induction
      generalizing x m t y I V z T B J Y o with
  | ind b ih =>
    have lr : Prior δ W k q ρ b := fun s r iz a p w => ih _ w s r iz a p rfl
    clear ih
    induction len : B.length using Nat.strong_induction_on generalizing m t y I V z T B J Y o with
    | h n rec =>
      by_cases ny : Y = []
      · subst Y
        rw [attach,List.map_nil,List.append_nil] at p hb
        cases r with
        | init fund e h =>
          cases s with
          | base v st low =>
            rw [←hb]
            exact (fund v st low e h iz p).mono (Finset.insert_subset_insert _
              (Finset.union_subset_union le_rfl Finset.subset_union_left))
        | bundle ent valid e h _ _ _ =>
          exact (bundle_bound r₀ l lr s ent valid iz e h p hb).mono (Finset.insert_subset_insert _
            (Finset.union_subset_union le_rfl Finset.subset_union_left))
        | tip head e =>
          cases s with
          | base v st low =>
            cases head with
            | first => rw [←hb];exact Forest.first_bound pay l e p v st low iz a
            | triple _ _ _ pos => omega
            | pair _ _ pos => omega
          | push s w b' =>
            exact (child_bound s w b' l lr head e iz p hb).mono
              (Finset.insert_subset_insert _ (Finset.union_subset_union le_rfl Finset.subset_union_left))
        | knot r head e _ =>
          exact (local_bound lr l r₀.low s r head e iz p hb).mono
            (Finset.insert_subset_insert _ (Finset.union_subset_union le_rfl Finset.subset_union_left))
        | @add _ _ _ _ _ _ _ v S U K B A Z w c o a' =>
          have lv : A.length < n := by
            have := List.length_pos_iff.mpr w.nz
            simp only [attach,List.length_append,List.length_map] at len;omega
          rw [←List.length_append] at c
          have iv : Below (I ∪ S) v := Finset.forall_mem_union.mpr
            ⟨fun _ ht => (iz _ ht).trans (o _ w.mem),o⟩
          rw [←List.length_append,←List.append_assoc] at p hb
          have out := rec _ lv (s.push w iz) c iv a' p hb rfl
          rw [Finset.union_assoc] at out
          exact out.mono (Finset.insert_subset_insert _ (Finset.union_subset_union le_rfl Finset.subset_union_left))
      exact tail_bound s r iz a l lr p hb ny

#print axioms tree_cost
end
end OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition

/- 普通森林的局部放置规则，与 R5TbmsPool 的名称约定一致。 -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Nested
open Forest (After attach)
open More (Bands Setup Entry ValidTail Trail)
open Further (Pool after_guard)
open Grove (mid)
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v w u : X} {I J S T : Finset X}
  {k q j n t : ℕ} {C D : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ} {m o : Key}
  {α β : Ordinal.{0}} {δ : Bands}

def Board (w : X) (δ : Bands) (W : Static L ((· < ·) : X → X → Prop)) (k q : ℕ) (ρ : ℕ → ℕ) (j : ℕ)
    (C : Env X) (m : Key) (t : ℕ) (V : Diagram) :=
  ∃ x T y, Seat δ W k q ρ x m t y T V ∧ Below T w ∧ W.edge j y w ∧ All W C (insert x T)

variable {δ : Bands} [IsWellOrder ℕ L]
section
variable (s : Setup W k q ρ δ j n)
variable (edge : W.edge n w u)
include s edge

theorem Board.init {G : Next.Root} (fund : Next.Fund G W k q) (r : Board w δ W k q ρ j C Nested.blank 0 V) (g : Fits W C w) :
    Board w δ W k q ρ j C ⟨V.length+1,[]⟩ (V.length+1) (V ++ G.body V.length) := by
  obtain ⟨x,T,y,a,b,e,f⟩ := r
  obtain ⟨z,v,gz,gv,zv,vp⟩ := Higher.pair edge s.step (C:=(C.guard j y).more T)
    (Fits.more.mpr ⟨Fits.guard.mpr ⟨g,e⟩,b⟩)
  obtain ⟨l,iz⟩ := Fits.more.mp gz
  obtain ⟨gz',yz⟩ := Fits.guard.mp l
  have gv' := (Fits.guard.mp (Fits.more.mp gv).1).1
  refine ⟨_,_,_,a.push (.init fund (s.scale.low.floor (W.weaken yz (mid s 0)))
    (s.scale.low.floor (W.weaken zv (mid s 0)))) iz,
    Finset.forall_mem_union.mpr ⟨b,by simp [W.valid (W.trans zv vp),W.valid vp]⟩,W.trans zv vp,?_⟩
  rw [←Finset.insert_union];exact Finset.forall_mem_union.mpr ⟨f,by simp [gz',gv']⟩

theorem Board.more (r : Board w δ W k q ρ j C m t V) (g : Fits W C w)
    (u : Global m t V.length o B ∨ ∃ P a b d, Use m P a b d ∧ Local P a b d t V.length o B) :
    Board w δ W k q ρ j C o (V.length+1) (V ++ B) := by
  obtain ⟨x,T,y,a,b,e,f⟩ := r
  obtain ⟨z,gz,zp⟩ := send edge s.step (C:=(C.guard j y).more T)
    (Fits.more.mpr ⟨Fits.guard.mpr ⟨g,e⟩,b⟩)
  obtain ⟨l,iz⟩ := Fits.more.mp gz
  obtain ⟨gz',yz⟩ := Fits.guard.mp l
  have yq := s.scale.low.floor (W.weaken yz (mid s 0))
  have h : Layer δ W k q ρ m t V.length y z {z} B o := by
    rcases u with w|⟨P,a,b,d,use,loc⟩
    · exact .tip w yq
    exact .knot use loc (W.weaken yz (mid s _)) yq
  refine ⟨_,_,_,a.push h iz,Finset.forall_mem_union.mpr ⟨b,by simpa using W.valid zp⟩,zp,?_⟩
  rw [←Finset.insert_union];exact Finset.forall_mem_union.mpr ⟨f,by simpa⟩

theorem Board.close (r : Board w δ W k q ρ j C m t V) (g : Fits W C w)
    (p : Path IBLP.D V) : ∃ S, All W C S ∧ Below S w ∧ Strong W S (R V) := by
  obtain ⟨x,T,y,a,b,e,f⟩ := r
  have yq := s.scale.low.floor (W.weaken e (mid s 0))
  have xp := W.valid (a.high yq)
  obtain ⟨z,gz,zp⟩ := send edge s.step (C:=(C.guard j y).more T)
    (Fits.more.mpr ⟨Fits.guard.mpr ⟨g,e⟩,b⟩)
  obtain ⟨l,iz⟩ := Fits.more.mp gz
  obtain ⟨gz',yz⟩ := Fits.guard.mp l
  refine ⟨insert x (T ∪ {z}),by rw [←Finset.insert_union];exact Finset.forall_mem_union.mpr ⟨f,by simpa⟩,
    (Finset.forall_mem_insert ..).mpr ⟨xp,Finset.forall_mem_union.mpr ⟨b,by simpa using W.valid zp⟩⟩,?_⟩
  cases a with
  | base _ c _ => exact c.mono (Finset.insert_subset_insert _ Finset.subset_union_left)
  | @push m o t y₀ z₀ S T V B h w i =>
    have a : After W k y T {z} [] := by
      refine ⟨Path.ofPrefix List.nil_prefix,⟨?_,by simpa using W.weaken (s.scale.low.floor (W.weaken yz (mid s 0))) s.lo⟩,?_⟩
      · rw [rank_empty,zero_add];exact .one
      simp only [Finset.mem_singleton,forall_eq];exact fun _ ht => iz _ (Finset.mem_union_right _ ht)
    rw [Finset.union_assoc]
    simpa only [attach,List.map_nil,List.append_nil] using tree_cost s.scale s.pay s.lo h w i a (by simpa [attach] using p)

theorem Board.pool_seed (h : Pool W D j w (R V)) (l : 0 < V.length) (g : Extends W D C j w) :
    Board w δ W k q ρ j C Nested.blank 0 V := by
  obtain ⟨x,gx,xp⟩ := send edge s.step g.1
  obtain ⟨S,gs,b,c⟩ := h (C.guard j x) (after_guard g xp)
  have kj := _root_.trans s.lo (show L q j by rw [←s.scale.low.base];exact mid s _)
  exact ⟨x,S,x,.base l (c.mono (Finset.subset_insert ..))
    (fun _ ht => W.weaken (Fits.guard.mp (gs _ ht)).2 kj),b,xp,
    (Finset.forall_mem_insert ..).mpr ⟨gx,fun _ ht => (Fits.guard.mp (gs _ ht)).1⟩⟩

theorem Board.pool_bundle {a b : ℕ} {P : Trail} (r : Board w δ W k q ρ j C m t V) (g : Extends W D C j w)
    (ent : Entry m t a b V.length o) (val : ValidTail P) (ne : P ≠ []) (payment : Pool W D j w (More.mass P)) :
    Board w δ W k q ρ j C o (V.length+1) (V ++ More.body a b V.length P) := by
  obtain ⟨x,T,y,d,bt,e,f⟩ := r
  obtain ⟨z,gz,zp⟩ := send edge s.step (C:=(C.guard j y).more T)
    (Fits.more.mpr ⟨Fits.guard.mpr ⟨g.1,e⟩,bt⟩)
  obtain ⟨l,iz⟩ := Fits.more.mp gz
  obtain ⟨gz',yz⟩ := Fits.guard.mp l
  obtain ⟨J,gj,bj,sj⟩ := (payment.succ edge s.step) (C.guard j z) (after_guard g zp)
  have idx : Index W δ.high z J (More.mass P) := ⟨sj,fun _ ht => W.weaken (Fits.guard.mp (gj _ ht)).2 s.hi⟩
  have h := d.push (.bundle ent ⟨val,ne⟩ (W.weaken yz (_root_.trans s.scale.rise s.hi)) idx
    (W.weaken yz (mid s _)) (s.scale.low.floor (W.weaken yz (mid s 0))) s.scale.top) iz
  refine ⟨_,_,_,h,Finset.forall_mem_union.mpr ⟨bt,(Finset.forall_mem_insert ..).mpr ⟨W.valid zp,bj⟩⟩,zp,?_⟩
  rw [←Finset.insert_union]
  exact Finset.forall_mem_union.mpr ⟨f,(Finset.forall_mem_insert ..).mpr ⟨gz',fun _ ht => (Fits.guard.mp (gj _ ht)).1⟩⟩


end

end
end OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
