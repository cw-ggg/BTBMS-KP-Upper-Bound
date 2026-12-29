import GroveCrown
import FerryRanks
/- Adapted from round3/tbms/GroveLayer.lean for variable exit coordinates. -/

/-! Based on ReachLayer. The marked blocks now carry reachable decorations and ordinal costs. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R4Tbms
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open Nested
open Forest (attach After join_eq tail_step)
open More (Trail ValidTail body body_len relocate span_pos Bands Entry)
open Further (slab)
open scoped Ordinal
noncomputable section

variable {δ : Bands}
variable {offset : ℕ}
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j t u a b h : ℕ} {C : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ}
variable {m P o F H : Key} {d c e i : ℕ}
inductive Layer (δ : Bands) (W : Static L ((· < ·) : X → X → Prop)) (k q : ℕ) (ρ : ℕ → ℕ) :
    Key → ℕ → ℕ → X → X → Finset X → Diagram → Key → ℕ → Prop
  | init {u : ℕ} {y z v : X} : W.edge q y z → W.edge q z v →
      Layer δ W k q ρ Nested.blank 0 u y z {z,v} (slab u) ⟨u+1,[]⟩ 0
  | bundle {m o : Key} {t a b u : ℕ} {i : Trail} {y z : X} {v : Finset X} {shift : ℕ} : Entry m t a b u o →
      (ValidTail i ∧ i ≠ []) → (shift = 0 ∨ (shift = 2 ∧ i = [[]])) →
      W.edge δ.base y z → Index W δ.high z v (More.mass i) → W.edge (ρ m.size) y z → W.edge q y z → L q δ.high →
      Layer δ W k q ρ m t u y z (insert z v) (body a b u i) o shift
  | tip {m o : Key} {t u : ℕ} {y z : X} {B : Diagram} : Global m t u o B → W.edge q y z → Layer δ W k q ρ m t u y z {z} B o 0
  | knot {m P o : Key} {a b d t u : ℕ} {y z : X} {B : Diagram} : Use m P a b d → Local P a b d t u o B →
      W.edge (ρ (P.size+1)) y z → W.edge q y z → Layer δ W k q ρ m t u y z {z} B o 0
  | add {m o d : Key} {t u : ℕ} {y z v : X} {S T J : Finset X} {B A Y : Diagram} {shift shift₂ : ℕ} : Layer δ W k q ρ m t u y z S B o shift →
      Layer δ W k q ρ o (u+1+shift) (u+B.length) z v T A d shift₂ → Below S v → After W k v T J Y →
      Layer δ W k q ρ m t u y z (S ∪ (T ∪ J)) (B ++ attach (u+B.length) A Y) o shift

inductive Seat (δ : Bands) (W : Static L ((· < ·) : X → X → Prop)) (k q : ℕ) (ρ : ℕ → ℕ) (x : X) :
    Key → ℕ → X → Finset X → Diagram → Prop
  | base {V : Diagram} {S : Finset X} : 0 < V.length → Strong W (insert x S) (R V) → (∀ t ∈ S, W.edge k x t) →
      Seat δ W k q ρ x Nested.blank 0 x S V
  | push {m o : Key} {t : ℕ} {y z : X} {S T : Finset X} {V B : Diagram} {shift : ℕ} : Seat δ W k q ρ x m t y S V → Layer δ W k q ρ m t V.length y z T B o shift → Below S z →
      Seat δ W k q ρ x o (V.length+1+shift) z (S ∪ T) (V ++ B)


theorem Layer.mem (r : Layer δ W k q ρ m t u y z T B o offset) : z ∈ T := by
  induction r with
  | init => simp
  | bundle | tip | knot => simp
  | add _ _ _ _ ih _ => exact Finset.mem_union_left _ ih

theorem Layer.edge (r : Layer δ W k q ρ m t u y z T B o offset) : W.edge q y z := by
  induction r with
  | init e _ => exact e
  | bundle _ _ _ _ _ _ e _ | tip _ e | knot _ _ _ e => exact e
  | add _ _ _ _ ih _ => exact ih

theorem Layer.nz (r : Layer δ W k q ρ m t u y z T B o offset) : B ≠ [] := by
  induction r with
  | init => exact Further.root.nz _
  | bundle => exact List.ne_nil_of_length_pos (by rw [body_len];exact span_pos _)
  | tip h _ => cases h <;> simp [lead]
  | knot _ h _ _ => cases h <;> simp
  | add _ _ _ _ ih _ => simp [ih]

theorem Layer.low (r : Layer δ W k q ρ m t u y z T B o offset) (l : L k q) : ∀ v ∈ T, W.edge k y v := by
  induction r with
  | init e h => simp [W.weaken e l,W.weaken (W.trans e h) l]
  | bundle _ _ _ _ idx _ e h => exact (Finset.forall_mem_insert ..).mpr ⟨W.weaken e l,fun _ ht => W.weaken (W.trans e (W.weaken (idx.2 _ ht) h)) l⟩
  | tip _ e | knot _ _ _ e => simpa using W.weaken e l
  | add a c _ o i j =>
    have f := W.weaken a.edge l
    have g := W.trans f (W.weaken c.edge l)
    exact Finset.forall_mem_union.mpr ⟨i,Finset.forall_mem_union.mpr
      ⟨fun _ ht => W.trans f (j _ ht),fun _ ht => W.trans g (o.2.1.2 _ ht)⟩⟩

theorem Layer.min (r : Layer δ W k q ρ m t u y z T B o offset) (l : L k q) : ∀ v ∈ T, z ≤ v := by
  induction r with
  | init _ h => simp [(W.valid h).le]
  | bundle _ _ _ _ idx _ _ _ => exact (Finset.forall_mem_insert ..).mpr ⟨le_rfl,fun _ ht => (W.valid (idx.2 _ ht)).le⟩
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

theorem Layer.support (r : Layer δ W k q ρ m t u y z T B o offset) :
    ∃ K, ∀ f, Copy W K (insert y T) f → Layer δ W k q ρ m t u (f y) (f z) (T.image f) B o offset := by
  induction r with
  | init e h =>
    refine ⟨{q},fun f c => ?_⟩
    rw [Finset.image_insert,Finset.image_singleton]
    exact .init (c.keep _ (by simp) _ (by simp) _ (by simp) e) (c.keep _ (by simp) _ (by simp) _ (by simp) h)
  | @bundle m o t a b u i y z v shift ent valid exit d n p e h =>
    obtain ⟨A,g⟩ := n.support
    refine ⟨insert q (insert δ.base (insert (ρ m.size) A)),fun f c => ?_⟩
    rw [Finset.image_insert]
    exact .bundle ent valid exit (c.keep _ (by simp) _ (by simp) _ (by simp) d)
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
  | @add m o d t u y z v S T J B A Y shift shift₂ r w b a i j =>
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
  | @push m o t y z S T V B shift a r b ih =>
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


theorem Layer.ok (w : Layer δ W k q ρ m t u y z T B o offset) (p : 0 < u) (l : t ≤ u) (g : Valid m t) :
    Good o (u+1) ∧ o.h ≤ u+1 := by
  induction w with
  | init => exact ⟨empty_good (by omega) _,le_rfl⟩
  | bundle ent valid _ _ _ _ _ _ =>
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

theorem Layer.inside (w : Layer δ W k q ρ m t u y z T B o offset) : offset < B.length := by
  induction w with
  | init => exact List.length_pos_iff.mpr (Further.root.nz _)
  | bundle _ _ ex _ _ _ _ _ =>
    rcases ex with rfl|⟨rfl,rfl⟩
    · rw [body_len];exact span_pos _
    rw [body_len];exact Nat.lt_succ_of_le (by decide)
  | tip h _ => cases h <;> simp [lead]
  | knot _ h _ _ => cases h <;> simp
  | add _ _ _ _ ih _ => rw [List.length_append];omega

/-- A nonzero exit always has the complete four-line packet at the front.
    Closed subtrees may follow it. -/
theorem Layer.exposed (w : Layer δ W k q ρ m t u y z T B o offset) (ne : offset ≠ 0) :
    offset = 2 ∧ ∃ a b, Entry m t a b u o ∧ Reach.pack a b u <+: B := by
  induction w with
  | init | tip | knot => contradiction
  | bundle ent _ ex _ _ _ _ _ =>
    obtain ⟨rfl,rfl⟩ := ex.resolve_left ne
    exact ⟨rfl,_,_,ent,List.prefix_refl _⟩
  | add _ _ _ _ ih _ =>
    obtain ⟨eq,a,b,e,pre⟩ := ih ne
    exact ⟨eq,a,b,e,pre.trans (List.prefix_append ..)⟩

theorem Seat.bounds (s : Seat δ W k q ρ x m t y I V) : 0 < V.length ∧ t ≤ V.length ∧ Valid m t := by
  induction s with
  | base a _ _ => exact ⟨a,Nat.zero_le _,.inl ⟨rfl,rfl⟩⟩
  | push _ r _ ih =>
    have := r.inside
    obtain ⟨⟨p,g⟩,le⟩ := r.ok ih.1 ih.2.1 ih.2.2
    rw [List.length_append]
    refine ⟨by omega,by omega,.inr ⟨⟨p,?_⟩,by omega⟩⟩
    intro _ _ _ _ j
    obtain ⟨a,b,c,d⟩ := g _ _ _ _ j
    exact ⟨a,b,c,by omega⟩

#print axioms Layer.inside
#print axioms Layer.exposed
#print axioms Layer.ok
#print axioms Seat.support

variable {f : ℕ → ℕ} {n : ℕ}
theorem Layer.move (r : Layer δ W k q ρ m t u y z T B o offset) (l : Lift f u n) (p : Safe (Clear f) m) :
    Layer δ W k q ρ (m.move f) (f t) (u+n) y z T (B.map (pushLine f)) (o.move f) offset ∧ Safe (Clear f) o := by
  induction r with
  | init e h =>
    refine ⟨?_,⟨l.clear,by simp⟩⟩
    simp only [Further.slab_move l,Key.move,Nested.blank,l.zero,l.next,List.map_nil];exact .init e h
  | @bundle m o t a b u i y z v shift ent valid exit d n r e h =>
    have e' : W.edge (ρ (m.move f).size) y z := by simpa using r
    rw [relocate l.high]
    cases ent with
    | global =>
      refine ⟨?_,⟨l.clear,by simp⟩⟩
      simp only [Key.move,Nested.blank,l.zero,l.one,l.next,List.map_nil]
      exact .bundle (.global _) valid exit d n r e h
    | localAt _ use =>
      refine ⟨?_,(p.sub use.tail).add _ _ l.clear⟩
      rw [Key.move_add,l.next]
      exact .bundle (.localAt _ (use.move _)) valid exit d n e' e h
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
  | @add m o d t u y z v S T J B A Y shift shift₂ r w b a i j =>
    have l' : Lift f (u+B.length) n := ⟨l.zero,l.one,l.mono,fun x hx => l.high x (by omega)⟩
    obtain ⟨r',p'⟩ := i l p
    have w' := (j l' p').1
    rw [l.high _ (by omega),show u+1+shift+n = u+n+1+shift by omega] at w'
    rw [List.map_append,l'.attach,show u+B.length+n=u+n+B.length by omega] at *
    exact ⟨by simpa only [List.length_map] using Layer.add r' (by simpa only [List.length_map] using w') b a,p'⟩


theorem Seat.fixed (s : Seat δ W k q ρ x m t y I V) (f : ℕ → ℕ) (g : ∀ i, i ≤ V.length → f i = i) :
    m.move f = m := by
  rcases s.bounds.2.2 with ⟨_,rfl⟩|⟨w,p⟩
  · simp [Nested.blank,Key.move,g _ (Nat.zero_le _)]
  exact Key.fixed (w.low p) (fun i hi => g i (hi.trans s.bounds.2.1))
theorem Layer.slide_copy (s : Seat δ W k q ρ x m t y I V) (r : Layer δ W k q ρ m t V.length y z T B o offset) (N i : ℕ) :
    ∃ d, Layer δ W k q ρ m t (V.length+i*N) y z T (B.map (pushLine (slide (V.length+1) N i))) d offset := by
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
end OrdinalBridge.TbmsLower.Higher.Multi.R4Tbms
