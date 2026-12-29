import R5KFairMobileUnionMinimum
set_option autoImplicit false
noncomputable section
namespace R5KFairMobileUnion
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobile
open R5KLowerRestart.FairRun (X graph)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairAudit R5KFairSimultaneous R5KFairSelect
open R5KWorlds (rank)
variable {α : Type} {w v u : World} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {i L m k n q : ℕ} {f g : X → X} {x : X} {A : N α} {σ : α → U} {τ : α → Obj}
  {a c : α} {F : Set Formula} {Γ : List (N α)} {s : Site} {r : List Bool}
variable {η : ℕ → U} {d : Tree F false true [goal Q]}
open Point

theorem digit_iff (n : ℕ) (p : Point) : p.val < om ^ (n : Ordinal) ↔ (high n p).val = 0 := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,← Nat.cast_one (R := Ordinal),← Nat.cast_add,add_comm,Nat.cast_add,
      Nat.cast_one,Ordinal.opow_add,Ordinal.opow_one,Ordinal.lt_mul_iff_div_lt Ordinal.omega0_pos.ne']
    rw [add_comm 1 n]
    change _ ↔ (pop^[n+1] p).val = 0
    rw [iterate_succ_apply,← pop_val]; exact ih p.pop

/-- Each point of the empty-key block has finite base-omega length. -/
theorem finite_digits (i : ℕ) : ∃ n, high n ⟨⟨[]⟩,i⟩ = first := by
  obtain ⟨t,h,l⟩ := (Ordinal.lt_opow_of_isSuccLimit Ordinal.omega0_pos.ne'
    Ordinal.isSuccLimit_omega0).mp (blockEnum i).property
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp h
  exact ⟨n,Point.ext (high_key ..) (((digit_iff n ⟨⟨[]⟩,i⟩).mp l).trans (by simp [first]))⟩

theorem paired_eq {p t : Point} {b : Pairs} (h : Board n w b) (a : (p,t) ∈ b)
    (e : high n p = first ∨ high n t = first) : p = t := by
  have eq : high n p = first ↔ high n t = first := by
    simpa only [high_first] using h.toFit.highEq a h.zero
  have restore (k : ℕ) (l : k ≤ n) (j : high k p = high k t) : p = t := by
    induction k with
    | zero => exact j
    | succ k ih =>
      rw [high_succ,high_succ] at j
      have d : (high k p).digit = (high k t).digit := h.low _ a k l
      apply ih (by omega)
      calc
        high k p = (high k p).pop.push (high k p).digit := (push_pop _).symm
        _ = (high k t).pop.push (high k t).digit := by rw [j,d]
        _ = high k t := push_pop _
  exact restore n le_rfl ((e.elim id eq.mpr).trans (e.elim eq.mp id).symm)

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

def Short (n : ℕ) (y : U) : Prop := ∀ i, y = extra i → high n ⟨⟨[]⟩,i⟩ = first

theorem Short.more {y : U} (t : Short n y) (l : n ≤ k) : Short k y := by
  intro i e
  induction l with
  | refl => exact t i e
  | step _ ih => rw [high_succ,ih]; exact high_first 1

theorem short_range {η : ℕ → U} (fin : (Set.range (code η)).Finite) : ∃ n, ∀ j, Short n (η j) := by
  choose len hl using finite_digits
  obtain ⟨n,b⟩ := (fin.image (fun x => (index x.1).elim (fun _ => 0) len)).bddAbove
  refine ⟨n,fun j i e => ?_⟩
  have h := b (Set.mem_image_of_mem _ (Set.mem_range_self j))
  simp only [code,atom,Equiv.apply_symm_apply,e,extra,Sum.elim_inr] at h
  exact Short.more (y := extra i) (n := len i) (by rintro k eq; cases eq; exact hl i) h i rfl

theorem rigid_slot {y z : U} {x : Obj} {b : Pairs} (h : Board n w b)
    (j : Aligns b y (decode x)) (e : Short n y ∨ (x = atom (index.symm z) ∧ Short n z)) :
    x = atom (index.symm y) := by
  rw [← encode_embed,← encode_decode x]
  apply congrArg encode
  have bound : Short n y ∨ (decode x = embed z ∧ Short n z) :=
    e.imp_right fun k => ⟨by rw [k.1,← encode_embed,decode_encode],k.2⟩
  generalize decode x = u at bound j ⊢
  rcases y with i|i <;> rcases u with a|a <;> simp only [Aligns] at j
  · subst a; rfl
  refine congrArg Sum.inr (paired_eq h j ?_).symm
  rcases bound with b|⟨eq,b⟩
  · exact .inl (b i rfl)
  cases z with
  | inl => cases eq
  | inr k => cases eq; exact .inr (b k rfl)

theorem AllLink.unique {ξ : ℕ → U} (h : AllLink n w ξ (code η)) (b : ∀ j, Short n (η j)) :
    ξ = η := by
  obtain ⟨_,a,j⟩ := h.align
  funext t
  have e := rigid_slot a (j t) (.inr ⟨rfl,b t⟩)
  exact (index.symm.injective (congrArg Prod.fst e)).symm

/-- No change of leaf address or of any slot, including unused slots. The
matching depth used by recovery is independent of the numerical price. -/
theorem Same.recycle_code (j : Same o ρ Q i L m v) (ht : d.height+1 < m) (cut : d.cuts < m)
    {o' : OrderD} {ρ' : Valuation} {i' L' : ℕ}
    (z : Visit body o' ρ' Q i' L' d initial w)
    (h : History body o' ρ' Q i' L' u s (code η) d [] initial w) :
    RecordAt o ρ Q i L v d s η := by
  obtain ⟨n,b⟩ := short_range (history_finite h (Set.finite_range initial))
  obtain ⟨ξ,a,t⟩ := j.recycle ht cut z h (le_max_left (L'+1) n)
  obtain rfl := a.unique (fun i => (b i).more (le_max_right ..))
  exact t

/-- A non-empty support forces arbitrarily long point codes on the same
address of the same proof. A single fixed code cannot match all lengths. -/
theorem Same.unbounded (j : Same o ρ Q i L m v) (ht : d.height+1 < m) (cut : d.cuts < m)
    {o' : OrderD} {ρ' : Valuation} {i' L' : ℕ} {δ : ℕ → Obj}
    (z : Visit body o' ρ' Q i' L' d initial w)
    (h : History body o' ρ' Q i' L' u s δ d [] initial w) {t : ℕ} (supp : (δ t).2 ≠ [])
    (n : ℕ) : ∃ ξ, AllLink n u ξ δ ∧ RecordAt o ρ Q i L v d s ξ ∧ ¬Short n (ξ t) := by
  obtain ⟨ξ,link,a⟩ := j.recycle ht cut z h (le_max_left (L'+1) n)
  have b := link.next (le_max_right ..)
  refine ⟨ξ,b,a,fun sh => ?_⟩
  obtain ⟨_,board,align⟩ := b.align
  exact supp (congrArg Prod.snd (rigid_slot (z := ξ t) board (align t) (.inl sh)))
end R5KFairMobileUnion
