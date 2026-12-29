import GroveBudget
/- Adapted from capfinal/FruitStep.lean for the joint system with Further.slab. -/

set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Grove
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
end OrdinalBridge.TbmsLower.Higher.Multi.Grove
