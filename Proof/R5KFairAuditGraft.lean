import R5KFairAuditPath

/-! A specified negative instance can be reached on a modified tree if
the original conclusion is negative. The original tree is unchanged on
the other side of the additional cut. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairAudit
open R5KLowerGap R5KFairCompile R5KLogic R5KWorlds
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic
variable {F : Set Formula} {B : Body} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {w : World} {i L m : ℕ} {p : Formula}

def graft (d : Tree F false true [goal Q]) (j : p ∈ F) (b : Source.Base p) (τ : ℕ → Bool) :
    Tree F false true [goal Q] :=
  .cut (tr τ true p)
    (.weak (by simp) (.source p j b ⟨τ,rfl⟩))
    (.weak (fun _ h => .tail _ h) d)

def cost (d : Tree F false true [goal Q]) (L : ℕ) := L+1+max 1 (d.height+1)+1

theorem grafted (d : Tree F false true [goal Q]) (j : p ∈ F) (b : Source.Base p) (τ : ℕ → Bool)
    (z : Core B o ρ Q i L w)
    (ht : (graft d j b τ).height+1 < m) (cap : (goal Q).depth ≤ L)
    (sm : (tr τ true p).depth ≤ L)
    (branch : ∃ v f, Step o ρ w v L (L+1+m) f ∧ No B o ρ v ((goal Q).map initial))
    (block : ∀ v, Lose o ρ v → Pay v (bank L (cost d L + 1)) →
      ∃ u f, Step o ρ v u L (cost d L) f ∧ No B o ρ u (tr (initial ∘ τ) true p)) :
    ∃ u, Observed B o ρ Q F i L u (tr (initial ∘ τ) true p) ∧
      Reach B o ρ Q (graft d j b τ) i L m w u (tr (initial ∘ τ) true p) := by
  obtain ⟨v,f,k,nr⟩ := branch
  have st : State B o ρ Q i L v initial false true [goal Q] := by
    refine ⟨z.move k,fun _ _ j => ?_,rfl,rfl,?_,?_⟩
    · cases j
    · intro A r; obtain rfl := List.mem_singleton.mp r; exact cap
    intro A r; obtain rfl := List.mem_singleton.mp r; exact nr
  have pv : Pay v (bank L (cost d L + 1)) := by
    apply k.paid.lower
    simp only [graft,Tree.height] at ht
    unfold bank cost; omega
  obtain ⟨u,g,s,h⟩ := block v k.lose pv
  have t : State B o ρ Q i L u initial false true [tr τ true p,goal Q] := by
    have mv := st.move s
    rw [fixed_initial] at mv
    exact mv.cons sm (by rwa [tr_map])
  have left := t.sub (Δ := [tr τ true p]) (by simp)
  have pu : Pay u (bank L (L+1)) := s.paid.lower (by unfold bank cost; omega)
  have trc := track _ s.lose pu sm (Nat.lt_succ_of_le sm) left.ready (left.no _ List.mem_cons_self)
  rw [tr_map] at trc
  refine ⟨u,⟨t.toCore,pu,.source p j b _ (fun a => left.ready (τ a)),h,trc⟩,
    v,f,k,.inr ⟨⟨st,k.paid.lower (by unfold bank; omega)⟩,?_⟩⟩
  rw [graft,Walk]
  refine ⟨u,g,s,.inl ?_⟩
  rw [fixed_initial,Walk,Walk]
  refine ⟨⟨t,?_⟩,⟨left,?_⟩,rfl,τ,rfl,rfl⟩ <;> apply s.paid.lower <;>
    simp only [Tree.height] <;> unfold bank cost <;> omega
end R5KFairAudit
