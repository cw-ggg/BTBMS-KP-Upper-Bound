import R5NewClockTags

/-! 一条统一行规则的截面和全部子域时钟在同一截断中同时实现。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Cut
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D} {K : Space D}
    {X : Type} {τ : Input D X} {t a : Obj D} {T : X → Obj D → Obj D → Obj D → Prop}
    (A : Frame W) (H : Ground A.view)

structure Ready (τ : Input D X) (T : X → Obj D → Obj D → Obj D → Prop) (t : Obj D) : Prop where
  outputs : ∀ x, WithinSet t τ x → ∀ b i, mem b t → mem i t →
    ∀ J, J = omegaObj D ∨ J = A.set → ∃ o, mem o t ∧ Sub o J ∧ ∀ y, mem y J → (mem y o ↔ T x b i y)
  solves : Solves A H τ T t

theorem ready (s : Prepared W 1 K) (k : Packs τ) (d : Uniform W τ T) :
    Require W K 1 (Ready A H τ T) := by
  let P := fun p : (X × Obj D) × Obj D => T p.1.1 p.1.2 p.2
  have q : Test W (extra (extra τ)) P := by
    intro Y υ π m f p b
    have n := (Subst.fst W (extra τ)).trans m
    exact d ((Subst.fst W τ).trans n) (n.pull (Mark.snd W τ)) (m.pull (Mark.snd W _)) p b
  have u := outputs s k.up.up q A.nums.omega
  have v := outputs s k.up.up q A.power.1
  refine ((u.and s.toWorking v).and s.toWorking (solves A H s k d)).weaken ?_
  rintro t _ ⟨⟨p,q⟩,_,_,w⟩
  refine ⟨?_,w⟩
  intro x m b i r j
  rintro _ (rfl|rfl)
  · exact p _ ((m.bind r).bind j)
  exact q _ ((m.bind r).bind j)

theorem obtain_ready (s : Prepared W 1 K) (v : W.has a) (k : Packs τ) (d : Uniform W τ T) :
    ∃ t, Hull A H K a t ∧ Ready A H τ T t := realize A H s v (ready A H s k d)

theorem ready_truth {u z : Obj D} {P : Truth.Body D (Truth.Inputs D X)}
    (s : Prepared W 1 K) (l : W.has u) (w : W.has z) (k : Packs τ)
    (d : Truth.Rule W (extra (extra (extra τ))) P) :
    Require W K 1 (Ready A H (extra τ) (Truth.readAt W u z P)) :=
  ready A H s k.up (Truth.read_uniform s.schemas A.nums l w d)

variable {A H}

theorem Hull.graph {b g : Obj D} (h : Hull A H K a t) (p : Sub b t)
    (v : W.has g) (m : MapOn (omegaObj D) b g) : mem g t := by
  refine h.rich.count g v (m.cover A.nums.omega v) ?_
  intro z u
  obtain ⟨x,r,y,k,rfl⟩ := m.1 _ u
  exact h.rich.pair _ _ (h.base.1 _ r) (p _ k)

theorem Hull.assignment {B F : Bool → Obj D} {y : Obj D} (h : Hull A H K a t)
    (p : Proof.Pool W B F) (v : ∀ b, Sub (B b) t) (m : mem y (Proof.Pool.domain F)) :
    mem y t := by
  obtain ⟨x,z,r,k,rfl⟩ := (mem_product _ _ _).mp m
  have b (j : Bool) (w : Obj D) (u : mem w (F j)) : mem w t := by
    obtain ⟨l,d⟩ := ((p.maps j).2 _).mp u
    exact h.graph (v j) l d
  exact h.rich.pair _ _ (b _ _ r) (b _ _ k)

end R5NewClock.Cut
