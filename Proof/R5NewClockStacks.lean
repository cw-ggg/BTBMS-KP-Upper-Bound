import R5NewClockFinite
import ZThree.MapInduction

/-! 内部任意长度的赋值列域。每列是以零收尾的右嵌套有序对。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
noncomputable section
namespace R5NewClock.Cut
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D} {K : Space D}
    {a t u : Obj D} {f : Obj D → Obj D}

def Cross (a x y : Obj D) :=
  (∀ z, mem z y → ∃ i, mem i a ∧ ∃ j, mem j x ∧ z = pair i j) ∧
    ∀ i, mem i a → ∀ j, mem j x → At y i j

theorem cross_iff (a x y : Obj D) : Cross a x y ↔ y = product a x := by
  constructor
  · rintro ⟨h,l⟩
    refine extensional fun z => ⟨fun m => ?_,fun m => ?_⟩
    · obtain ⟨i,k,j,q,rfl⟩ := h _ m
      exact (pair_mem_product _ _ _ _).mpr ⟨k,q⟩
    obtain ⟨i,j,k,q,rfl⟩ := (mem_product _ _ _).mp m
    exact l _ k _ q
  rintro rfl
  refine ⟨?_,fun _ h _ k => (pair_mem_product _ _ _ _).mpr ⟨h,k⟩⟩
  intro z v
  obtain ⟨i,j,h,k,rfl⟩ := (mem_product _ _ _).mp v
  exact ⟨i,h,j,k,rfl⟩

theorem cross_op (u : W.has a) : Operation W (fun _ => Cross a) := by
  refine ⟨?_,fun _ _ _ l => ⟨_,Scope.product u l,(cross_iff _ _ _).mpr rfl⟩,?_⟩
  · intro X τ i x y _ h k
    apply Plain.grade
    refine Plain.and (Plain.forallPart false k ?_) (Plain.forallPart false (Mark.const u) ?_)
    · intro Y υ π m z t
      refine Plain.existsPart false (Mark.const u) ?_
      intro Z κ σ n j r
      refine Plain.existsPart false ((m.trans n).pull h) ?_
      intro T ξ ρ e l p
      exact Plain.pair ((n.trans e).pull t) (e.pull r) p
    intro Y υ π m z t
    refine Plain.forallPart false (m.pull h) ?_
    intro Z κ σ n j r
    exact Plain.entry ((m.trans n).pull k) (n.pull t) r
  intro _ _ y z _ _ _ _ p q
  exact ((cross_iff _ _ _).mp p).trans ((cross_iff _ _ _).mp q).symm

structure Stacks (W : Scope D) (a u : Obj D) (f : Obj D → Obj D) : Prop where
  has : W.has u
  levels : SetMap W (omegaObj D) f
  first : f (natObj D D.B.zero) = dbl (natObj D D.B.zero) (natObj D D.B.zero)
  next : ∀ i, f (natObj D (D.B.succ i)) = product a (f (natObj D i))
  all : ∀ x, mem x u ↔ ∃ i : M.N, mem x (f (natObj D i))

theorem build_stacks (s : Schemas W 1) (n : Numerical W) (h : W.has a) :
    ∃ u f, Stacks W a u f := by
  obtain ⟨f,d,b,q⟩ := (cross_op h).iterate n (Scope.dbl n.zero n.zero) s
  obtain ⟨v,t,e⟩ := d.range n.omega
  refine ⟨_,f,Scope.union t,d,b,fun i => (cross_iff _ _ _).mp (q i),?_⟩
  intro x
  rw [mem_union]
  constructor
  · rintro ⟨y,m,l⟩
    obtain ⟨i,k,rfl⟩ := (e _).mp m
    obtain ⟨j,rfl⟩ := (numbers _).mp k
    exact ⟨j,l⟩
  exact fun ⟨i,k⟩ => ⟨_,(e _).mpr ⟨_,nat_mem _ i,rfl⟩,k⟩

theorem Stacks.empty (h : Stacks W a u f) : mem (natObj D D.B.zero) u :=
  (h.all _).mpr ⟨D.B.zero,by rw [h.first]; exact (mem_dbl _ _ _).mpr (.inl rfl)⟩

theorem Stacks.push (h : Stacks W a u f) {i x : Obj D} (m : mem i a) (l : mem x u) :
    mem (pair i x) u := by
  obtain ⟨j,k⟩ := (h.all _).mp l
  exact (h.all _).mpr ⟨D.B.succ j,by rw [h.next]; exact (pair_mem_product _ _ _ _).mpr ⟨m,k⟩⟩

theorem Stacks.inside (h : Stacks W a u f) (s : Schemas W 1) (n : Numerical W)
    (g : Rich W K t) (v : Sub a t) (z : mem (natObj D D.B.zero) t) : Sub u t := by
  have b : Sub (f (natObj D D.B.zero)) t := by
    rw [h.first]
    intro x m
    rcases (mem_dbl _ _ _).mp m with rfl|rfl <;> exact z
  have p := sub_plain (Mark.id W) (Mark.const g.has)
  have r : ∀ i, Sub (f (natObj D i)) t := by
    refine h.levels.induct n (s.rules 1 le_rfl) (p.grade false 1) b ?_
    intro i l x m
    rw [h.next] at m
    obtain ⟨a,b,ma,k,rfl⟩ := (mem_product _ _ _).mp m
    exact g.pair a b (v _ ma) (l _ k)
  intro x l
  obtain ⟨i,m⟩ := (h.all _).mp l
  exact r i _ m

end R5NewClock.Cut
