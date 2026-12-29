import R5KTripleReflect

/-! Reuse the original control twice after reflecting the old points.
The two copies of its start are new positions strictly before that start. -/
set_option autoImplicit false
namespace R5KTriple
open QB QB.History R5KCollapse
variable {n : ℕ} {P : Route n} {S : Finset P.Name} {w : World P}
  {c d : P.Name} {q r : Word P.Name}

private theorem next_point (fair : P.Fair) (ctrl : E P q c d) (high : Cheaper (Z 0) q)
    (small : E P r c d) (closed : Closed r) (lt : Cheaper r q)
    (J : Finset (Word Unit)) (reg : shape r ∈ J) (below : ∀ a ∈ S, a < c) :
    ∃ x, (∀ a ∈ S, a < x) ∧ x < c ∧ E P r x c ∧
      ∀ {a p}, a ∈ S → Marked S J p → E P p a c → E P p a x := by
  have left : ∀ a ∈ insert c S, a < d := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact ctrl.lt
    exact (below a ha).trans ctrl.lt
  obtain ⟨g,b⟩ := mirror fair ctrl high J left
  have inc : S ⊆ insert c S := Finset.subset_insert _ _
  have cut : c ∈ insert c S := Finset.mem_insert_self _ _
  have fixed {a} (ha : a ∈ S) := b.fixed (inc ha) (below _ ha)
  refine ⟨g c,fun a ha => (fixed ha).symm.trans_lt (b.mono (inc ha) cut (below a ha)),
    b.below cut,?_,?_⟩
  · have e := b.terminal cut ⟨reg,fun i hi => (closed i hi).elim⟩ lt small
    rwa [closed.rename_eq] at e
  · intro a p ha hp e
    have k := b.inside (inc ha) cut ⟨hp.1,fun i hi => inc (hp.2 i hi)⟩ e
    rwa [fixed ha,rename_same (f := g) (q := p) (fun i hi => fixed (hp.2 i hi))] at k

theorem triple (fair : P.Fair) (hc : c ∈ w.S) (ctrl : E P q c w.d) (high : Cheaper (Z 0) q)
    (legal : Legal r) (closed : Closed r) (lt : Cheaper r q) (I : Finset (Word Unit)) :
    ∃ v f z x, Allocation w v c q r I f z x := by
  classical
  let J := insert (shape r) (w.I ∪ I)
  have reg : shape r ∈ J := Finset.mem_insert_self _ _
  have inc : w.I ⊆ J := fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
  have extra : I ⊆ J := fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
  obtain ⟨f,a⟩ := mirror fair ctrl high J w.below
  let T := w.S.image f
  have below : ∀ y ∈ T, y < c := by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
    exact a.below hu
  have small := ctrl.lower fair legal lt (fun i hi => (closed i hi).elim)
  obtain ⟨z,late,zc,reserve,_⟩ := next_point fair ctrl high small closed lt J reg below
  have below' : ∀ y ∈ insert z T, y < c := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact zc
    exact below _ hy
  obtain ⟨x,later,xc,fresh,copies⟩ := next_point fair ctrl high small closed lt J reg below'
  have mz : z ∈ insert z T := Finset.mem_insert_self _ _
  have add : T ⊆ insert z T := Finset.subset_insert _ _
  have bridge := copies mz ⟨reg,fun i hi => (closed i hi).elim⟩ reserve
  let v : World P := ⟨c,insert x (insert z T),J,w.A,by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact xc
    exact below' _ hy,w.nonempty⟩
  have old {u} (hu : u ∈ w.S) : f u ∈ T := Finset.mem_image_of_mem _ hu
  refine ⟨v,f,z,x,⟨a.realize hc inc (fun _ h => Finset.mem_insert_of_mem (add (old h))) inc rfl rfl,
    extra,reg,Finset.mem_insert_of_mem mz,Finset.mem_insert_self _ _,fun hu => late _ (old hu),
    later _ mz,xc,bridge,reserve,fresh,?_⟩⟩
  intro u p hu hp l e
  have mark : Marked w.S J p := ⟨inc hp.1,hp.2⟩
  have mark' := mark.image f
  exact copies (add (old hu)) ⟨mark'.1,fun i hi => add (mark'.2 i hi)⟩ (a.terminal hu mark l e)

#print axioms reflect
#print axioms triple
end R5KTriple
