import R5KFairCutTraceSep
set_option autoImplicit false
noncomputable section
namespace R5KFairCutTrace
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobilePairs
open R5KFairMobile (Point Pairs Board startBoard om)
open R5KLowerRestart.FairRun (X graph)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairAudit R5KFairSimultaneous R5KFairSelect
open R5KWorlds (rank)
variable {α : Type} {w v u : World} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {i L m k n q : ℕ} {f g : X → X} {x : X} {A : N α} {σ : α → U} {τ : α → Obj}
  {a c : α} {F : Set Formula} {Γ : List (N α)} {s : Site} {r : List Bool}
open R5KFairMobile.Point R5KFairMobilePairs.Raw
open R5KFairMobileUnion (paired_eq finite_digits)
variable {η ξ : ℕ → U} {δ : ℕ → Obj} {d : Tree F false true [goal Q]}
theorem history_finite {δ : ℕ → Obj} {e : Tree F a c Γ}
    (h : History body o ρ Q i L u s δ e r τ w) (b : (Set.range τ).Finite) :
    (Set.range δ).Finite := by
  induction e generalizing w r with
  | ident | refl | subst | good | test => simp [History] at h
  | source =>
    rw [History] at h; obtain ⟨_,_,θ,_,rfl⟩ := h
    exact b.subset (Set.range_comp_subset_range θ τ)
  | weak _ _ ih => rw [History] at h; exact ih h.2 b
  | left _ ih | right _ ih | ex _ _ ih =>
    rw [History] at h; obtain ⟨_,f,_,_,j⟩ := h
    exact ih j (by rw [Set.range_comp]; exact b.image _)
  | both _ _ ih jh | cut _ _ _ ih jh =>
    rw [History] at h; obtain ⟨_,f,_,j|j⟩ := h
    · exact ih j.2 (by rw [Set.range_comp]; exact b.image _)
    exact jh j.2 (by rw [Set.range_comp]; exact b.image _)
  | all _ ih =>
    rw [History] at h; obtain ⟨_,f,x,_,_,_,j⟩ := h
    apply ih j
    apply ((b.image (shift f)).insert x).subset
    rintro _ ⟨_|a,rfl⟩
    · exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ ⟨_,⟨a,rfl⟩,rfl⟩


theorem rigid {y : U} {x : Obj} {b : Pairs} (h : Board n w b) (j : Aligns b y (read x))
    (e : Tiny n y ∨ ∀ p ∈ (read x).pts, high n p = first) : read x = y.val := by
  obtain ⟨g,m,r⟩ := j
  rw [← r] at e ⊢
  refine act_eq fun p l => (paired_eq h (m p l) ?_).symm
  rcases e with e|e
  · exact .inl (e _ l)
  exact .inr (e _ (by rw [pts_act]; exact List.mem_map_of_mem l))

theorem rigid_out (h : AllLink n w η δ) (e : ∀ i, Tiny n (η i)) : δ = out η := by
  obtain ⟨_,b,a⟩ := h.align
  funext i; apply read_inj; rw [read_out]; exact rigid b (a i) (.inl (e i))

theorem Tiny.more {y : U} (t : Tiny n y) (l : n ≤ k) : Tiny k y := by
  intro p m
  induction l with
  | refl => exact t p m
  | step _ ih => rw [high_succ,ih]; exact high_first 1

theorem finite_tiny (h : (Set.range (out η)).Finite) : ∃ n, ∀ i, Tiny n (η i) := by
  let u := Set.range (out η)
  have fin : (⋃ x ∈ u, {p | p ∈ (read x).pts}).Finite := h.biUnion fun x _ => List.finite_toSet _
  choose len hl using finite_digits
  obtain ⟨n,l⟩ := (fin.image (fun p => len p.num)).bddAbove
  refine ⟨n,fun i p m => ?_⟩
  have b : len p.num ≤ n := l (Set.mem_image_of_mem _ (Set.mem_biUnion (Set.mem_range_self i)
    (show p ∈ (read (out η i)).pts by rwa [read_out])))
  have e : high (len p.num) p = first := by
    have t := hl p.num; rw [← (η i).property.2 p m] at t; exact t
  clear l
  induction b with
  | refl => exact e
  | step _ ih => rw [high_succ,ih]; exact high_first 1

theorem recover_closed (z : Visit body o ρ Q i L d R5KFairCompile.initial w)
    (h : History body o ρ Q i L u s (out η) d [] R5KFairCompile.initial w) : Path s η d [] init := by
  obtain ⟨n,b⟩ := finite_tiny (history_finite h (Set.finite_range R5KFairCompile.initial))
  obtain ⟨ξ,p,r⟩ := recover_root z h (le_max_left (L+1) n)
  obtain ⟨_,j,a⟩ := (r.next (le_max_right ..)).align
  have eq : η = ξ := by
    funext i; apply Subtype.ext
    have e := rigid j (a i) (.inr (by rw [read_out]; exact b i))
    rwa [read_out] at e
  rwa [eq]
end R5KFairCutTrace
