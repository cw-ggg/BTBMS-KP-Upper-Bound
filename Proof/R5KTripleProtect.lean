import R5KTripleBudget

/-! Compose a copied path with the legally weakened guard at the old endpoint. -/
set_option autoImplicit false
namespace R5KTriple
open QB QB.History R5KCollapse
variable {n : ℕ} {P : Route n} {w v : World P} {c z x : P.Name} {q r p : Word P.Name}
  {f : P.Name → P.Name} {I : Finset (Word Unit)}

theorem protect (fair : P.Fair) (hc : c ∈ w.S) (ctrl : E P q c w.d) (high : Cheaper (Z 0) q) :
    ∃ v f, v.d = w.d ∧ v.A = w.A ∧ v.I = w.I ∧ Keep w v q id ∧ Keep w v q f ∧
      (∀ a ∈ w.S, f a < c) ∧ (∀ a ∈ w.S, a < c → f a = a) := by
  obtain ⟨f,a⟩ := mirror fair ctrl high w.I w.below
  let v : World P := ⟨w.d,w.S ∪ w.S.image f,w.I,w.A,by
    intro y hy
    rcases Finset.mem_union.mp hy with old|new
    · exact w.below y old
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp new
    exact (a.below hu).trans (w.below _ hc),w.nonempty⟩
  have stay : Keep w v q id := by
    refine ⟨⟨fun h => Finset.mem_union_left _ h.1,fun _ _ l => l,fun _ => le_rfl,
      Finset.Subset.refl _,Finset.Subset.refl _,?_⟩,?_⟩
    · intro u y p _ _ _ e; rwa [rename_id]
    · intro u p _ _ _ e; rwa [rename_id]
  refine ⟨v,f,rfl,rfl,rfl,stay,⟨⟨fun h => Finset.mem_union_right _ (Finset.mem_image_of_mem _ h.1),
    fun h k => a.mono h.1 k.1,fun h => a.left h.1,Finset.Subset.refl _,Finset.Subset.refl _,?_⟩,?_⟩,
    fun _ h => a.below h,fun _ h => a.fixed h⟩
  · intro u y p hu hy hp e
    exact a.inside hu.1 hy.1 ⟨hp.1,fun i hi => (hp.2 i hi).1⟩ e
  · intro u p hu hp l e
    have k := a.terminal hu ⟨hp.1,hp.2⟩ l e
    exact k.trans (ctrl.lower fair k.legal (left_lt l fun i hi => a.left (hp.2 i hi))
      (fun i hi => (k.fit _ hi).trans k.lt.le))

theorem Allocation.install (a : Allocation w v c q r I f z x) (fair : P.Fair)
    (reg : shape p ∈ I) (legal : Legal p) (fit : Supported (· ∈ w.S) p) (lt : Cheaper p r) :
    Listed v x (rename f p) ∧ E P (rename f p) x v.d := by
  have small : Supported (InPrefix v x) (rename f p) := by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := rename_visible.mp hy
    exact ⟨a.mem (w.pre (fit _ hu)),(a.late (fit _ hu)).trans a.zx⟩
  refine ⟨⟨by rw [shape_rename]; exact a.extra reg,small⟩,a.fresh.lower fair ?_ ?_
    (fun y hy => (small _ hy).2.le)⟩
  · exact legal.rename fun u y hu hy => a.mono (w.pre (fit u hu)) (w.pre (fit y hy))
  · exact left_lt lt fun y hy => a.left (w.pre (fit y hy))

theorem allocate (fair : P.Fair) {ρ : ℕ → Ordinal.{0}} {o : P.Name → Ordinal.{0}}
    (mo : Monotone o) (lost : Lose ρ o w) (pay : Pay w q) (high : Cheaper (Z 0) q)
    (legal : Legal r) (closed : Closed r) (lt : Cheaper r q) (I : Finset (Word Unit)) :
    ∃ v c f z x, Allocation w v c q r I f z x ∧ Lose ρ o v ∧ Pay v r ∧ v.d < w.d ∧
      ∀ u g, Future v u x g → Keep w u q (g ∘ f) ∧ Pay u r := by
  obtain ⟨c,hc,e⟩ := pay
  obtain ⟨v,f,z,x,a⟩ := triple fair hc e high legal closed lt I
  exact ⟨v,c,f,z,x,a,a.lose mo lost,a.pay,a.endpoint.trans_lt e.lt,fun _ _ => a.follow closed⟩

#print axioms protect
#print axioms allocate
end R5KTriple
