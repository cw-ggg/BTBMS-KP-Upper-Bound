import R5NewClockInvariant

/-! 取值域任意时，工作域中的所有数列构成一个集合。
所用闭包来自上游对可数子集封闭的传递集合。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D} {K : Space D}
    {a b g x y : Obj D}

theorem functions (s : Prepared W 1 K) (v : W.has b) :
    ∃ u, Functions W (omegaObj D) b u := by
  have n := s.numbers.omega
  obtain ⟨t,h,p,r⟩ := (transitive_requirement s).realize s (Scope.adj n v)
  have i : Sub (omegaObj D) t := fun _ m => p _ ((mem_adj _ _ _).mpr (.inl m))
  have j : Sub b t := r _ (p _ ((mem_adj _ _ _).mpr (.inr rfl)))
  obtain ⟨u,w,e⟩ := (map_plain (Mark.const n) (Mark.const v) (Mark.id W)).fast.sep h.has
  refine ⟨u,w,fun z => (e _).trans ⟨fun ⟨m,l⟩ => ⟨Scope.down h.has m,l⟩,?_⟩⟩
  rintro ⟨k,l⟩
  refine ⟨h.count z k (l.cover n k) ?_,l⟩
  intro x m
  obtain ⟨x,t,y,v,rfl⟩ := l.1 _ m
  exact h.pair _ _ (i _ t) (j _ v)

theorem map_of_relation {P : Obj D → Obj D → Prop} (d : LocalRelation W P)
    (l : W.has a) (v : W.has b) (q : ∀ i, mem i a → ∃! y, mem y b ∧ P i y) :
    ∃ g, W.has g ∧ MapOn a b g ∧ ∀ i y, At g i y ↔ mem i a ∧ mem y b ∧ P i y := by
  let Q := fun z => ∃ i, mem i a ∧ ∃ y, mem y b ∧ z = pair i y ∧ P i y
  have f : Plain W (OneArg D) Q := by
    refine Plain.existsPart false (Mark.const l) ?_
    intro X τ π m i h
    refine Plain.existsPart false (Mark.const v) ?_
    intro Y υ σ n y t
    exact (Plain.pair ((m.trans n).pull (Mark.id W)) (n.pull h) t).and (d (n.pull h) t)
  obtain ⟨g,w,e⟩ := f.fast.sep (Scope.product l v)
  have h (i y) : At g i y ↔ mem i a ∧ mem y b ∧ P i y := by
    refine (e _).trans ⟨?_,fun ⟨r,t,p⟩ => ⟨(pair_mem_product _ _ _ _).mpr ⟨r,t⟩,_,r,_,t,rfl,p⟩⟩
    rintro ⟨_,j,r,z,t,k,p⟩
    obtain ⟨rfl,rfl⟩ := pair_injective k
    exact ⟨r,t,p⟩
  refine ⟨g,w,⟨?_,?_,?_⟩,h⟩
  · intro z m
    obtain ⟨i,r,y,t,k,_⟩ := ((e _).mp m).2
    exact ⟨_,r,_,t,k⟩
  · intro i m x _ y _ p t
    exact (q _ m).unique ((h _ _).mp p).2 ((h _ _).mp t).2
  intro i m
  obtain ⟨y,⟨t,p⟩,_⟩ := q _ m
  exact ⟨y,t,(h _ _).mpr ⟨m,t,p⟩⟩

theorem constant (l : W.has a) (v : W.has b) (n : mem y b) :
    ∃ g, W.has g ∧ MapOn a b g := by
  have d : LocalRelation W (fun _ z => z = y) :=
    fun _ _ _ _ _ k => Plain.eq k (Mark.const (Scope.down v n))
  obtain ⟨g,w,h,_⟩ := map_of_relation d l v (fun _ _ => ⟨_,⟨n,rfl⟩,fun _ m => m.2⟩)
  exact ⟨_,w,h⟩

theorem patch (l : W.has a) (v : W.has b) (n : mem x a) (m : mem y b)
    (w : W.has g) (h : MapOn a b g) : ∃ z, W.has z ∧ MapOn a b z ∧ At z x y ∧
      ∀ i u, i ≠ x → (At z i u ↔ At g i u) := by
  let P := fun i u => (i=x ∧ u=y) ∨ (i≠x ∧ At g i u)
  have d : LocalRelation W P := by
    intro X τ i u r t
    have e := Plain.eq r (Mark.const (Scope.down l n))
    exact (e.and (Plain.eq t (Mark.const (Scope.down v m)))).or
      (e.neg.and (Plain.entry (Mark.const w) r t))
  have e (i) (a : mem i a) : ∃! u, mem u b ∧ P i u := by
    by_cases k : i=x
    · exact ⟨_,⟨m,.inl ⟨k,rfl⟩⟩,fun _ p => (p.2.resolve_right fun q => q.1 k).2⟩
    obtain ⟨z,t,p⟩ := h.2.2 i a
    exact ⟨z,⟨t,.inr ⟨k,p⟩⟩,fun _ q => h.2.1 _ a _ q.1 _ t
      (q.2.resolve_left fun j => k j.1).2 p⟩
  obtain ⟨z,k,p,q⟩ := map_of_relation d l v e
  refine ⟨z,k,p,(q _ _).mpr ⟨n,m,.inl ⟨rfl,rfl⟩⟩,?_⟩
  intro i u r
  refine (q _ _).trans ⟨fun t => (t.2.2.resolve_left fun j => r j.1).2,?_⟩
  exact fun t => ⟨(h.1.read t).1,(h.1.read t).2,.inr ⟨r,t⟩⟩

end R5NewClock.Proof
