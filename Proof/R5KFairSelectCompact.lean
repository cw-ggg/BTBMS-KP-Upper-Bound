import R5KFairSelectStrategy

/-! Coherent finite choices without a single infinite run. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairSelect
open R5KFairEscape R5KFairSimultaneous R5KFairAudit R5KFairCompile R5KLogic R5KLowerGap
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic Function
open R5KLowerRestart.FairRun (X)
open R5KWorlds
open R5KLowerRestart.FairRun (graph)
open scoped Classical

/-- A finite-valued observation at each index can be chosen once for all
finite experiments. The experimental worlds themselves need not coincide. -/
theorem compact {I A W : Type*} (alts : I → Finset A) (base : ℕ → W → Prop)
    (mono : ∀ m n w, m ≤ n → base n w → base m w)
    (test : W → I → A → Prop)
    (start : ∀ n (S : Finset I), ∃ w, base n w ∧ ∀ i ∈ S, ∃ a ∈ alts i, test w i a) :
    ∃ f : I → A, (∀ i, f i ∈ alts i) ∧
      ∀ n (S : Finset I), ∃ w, base n w ∧ ∀ i ∈ S, test w i (f i) := by
  let ok (P : Set (I × A)) := ∀ n (S : Finset I) (T : Finset (I × A)), (↑T : Set _) ⊆ P →
    ∃ w, base n w ∧ (∀ i ∈ S, ∃ a ∈ alts i, test w i a) ∧ ∀ t ∈ T, test w t.1 t.2
  have zero : ok ∅ := by
    intro n S T j
    obtain ⟨w,b,k⟩ := start n S
    exact ⟨w,b,k,fun t e => (j e).elim⟩
  have ex : ∃ P, Maximal ok P := by
    refine (zorn_subset_nonempty {P | ok P} ?_ ∅ zero).imp fun _ h => h.2
    intro c sub ch ne
    refine ⟨⋃₀ c,?_,fun _ h => Set.subset_sUnion_of_mem h⟩
    intro n S T j
    have find : ∃ p ∈ c, (↑T : Set _) ⊆ p := by
      induction T using Finset.induction_on with
      | empty => exact ⟨_,ne.choose_spec,by simp⟩
      | @insert x T _ ih =>
        rw [Finset.coe_insert,Set.insert_subset_iff] at j
        obtain ⟨a,b,d⟩ := ih j.2
        obtain ⟨p,q,r⟩ := j.1
        obtain ⟨u,i,y,z⟩ := ch.directedOn a b p q
        exact ⟨u,i,by rw [Finset.coe_insert,Set.insert_subset_iff]; exact ⟨z r,d.trans y⟩⟩
    obtain ⟨_,a,b⟩ := find
    exact sub a n S T b
  obtain ⟨P,best⟩ := ex
  have pick (i : I) : ∃ a ∈ alts i, (i,a) ∈ P := by
    by_contra! fail
    have bad (a : A) (r : a ∈ alts i) : ∃ (n : ℕ) (S : Finset I) (T : Finset (I × A)),
        (↑T : Set _) ⊆ insert (i,a) P ∧ ∀ w, base n w → (∀ j ∈ S, ∃ b ∈ alts j, test w j b) →
          ¬∀ t ∈ T, test w t.1 t.2 := by
      have h : ¬ok (insert (i,a) P) := fun u => fail a r
        (best.2 u (Set.subset_insert ..) (Set.mem_insert ..))
      unfold ok at h
      exact not_forall.mp h |>.imp fun _ d => by
        obtain ⟨S,y⟩ := not_forall.mp d
        obtain ⟨T,z⟩ := not_forall.mp y
        obtain ⟨k,l⟩ := Classical.not_imp.mp z
        exact ⟨S,T,k,fun w b e x => l ⟨w,b,e,x⟩⟩
    choose! n S T h using bad
    let U := (alts i).biUnion T
    obtain ⟨w,b,y,z⟩ := best.1 ((alts i).sup n) (insert i ((alts i).biUnion S))
      (U.filter (· ∈ P)) (fun _ t => (Finset.mem_filter.mp t).2)
    obtain ⟨a,r,k⟩ := y i (Finset.mem_insert_self ..)
    apply (h a r).2 w (mono _ _ _ (Finset.le_sup (f := n) r) b)
      (fun j t => y j (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨_,r,t⟩)))
    intro t l
    rcases (h a r).1 l with e|e
    · subst t; exact k
    exact z t (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨_,r,l⟩,e⟩)
  choose f a r using pick
  refine ⟨f,a,fun n S => ?_⟩
  let g := fun i => (i,f i)
  obtain ⟨w,b,_,h⟩ := best.1 n ∅ (S.image g) (by
    intro t j; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp j; exact r i)
  exact ⟨w,b,fun i m => h (g i) (Finset.mem_image_of_mem _ m)⟩
end R5KFairSelect
