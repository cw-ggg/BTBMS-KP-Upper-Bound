import R5KFairCutTraceFit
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
open R5KFairMobileUnion (Scope)
variable {b : Pairs} {δ : α → U} {P : N (Option α)}

theorem Match.lower (h : Match n b) (l : k ≤ n) : Match k b :=
  ⟨h.toFit.weaken l,h.zero,h.left,h.right⟩

/-- Only quantifiers need an extra digit. Atomic formulas work at depth zero. -/
theorem congruent (A : N α) (h : Match n b) (d : A.depth ≤ n)
    (j : ∀ i ∈ A.params, Carries b (σ i) (δ i)) : N.Holds V σ A ↔ N.Holds V δ A := by
  induction A generalizing n b with
  | atom s e i l =>
    have t := h.atomic (j i List.mem_cons_self) (j l (List.mem_cons_of_mem _ List.mem_cons_self))
    cases e <;> simp only [N.Holds,sign,if_true,Bool.false_eq_true,if_false,t.1,t.2]
  | bin s A B ih jh =>
    rw [N.depth] at d
    have a := ih h (by omega) (fun i m => j i (List.mem_append_left _ m))
    have c := jh h (by omega) (fun i m => j i (List.mem_append_right _ m))
    rw [N.Holds,N.Holds,a,c]
  | quant s P ih =>
    rw [N.depth] at d
    have step {b : Pairs} {u v : _ → U} (m : Match n b)
        (r : ∀ i ∈ (N.quant s P).params, Carries b (u i) (v i)) (x : U) :
        ∃ y, N.Holds V (R5KLogic.extend u x) P ↔ N.Holds V (R5KLogic.extend v y) P := by
      obtain ⟨t,y,sub,h,k,_⟩ := (m.lower d).extend x
      refine ⟨y,ih h le_rfl ?_⟩
      rintro (_|i) e; exact k; exact (r i ((N.mem_quant ..).mpr e)).sub sub
    have a := step h j
    have c := step h.symm (u := δ) (v := σ) (fun i e => reverse h (j i e))
    cases s <;> simp only [N.Holds,Bool.false_eq_true,if_false,if_true] <;> constructor
    · intro f x; obtain ⟨y,e⟩ := c x; exact e.mpr (f y)
    · intro f x; obtain ⟨y,e⟩ := a x; exact e.mpr (f y)
    · rintro ⟨x,u⟩; obtain ⟨y,e⟩ := a x; exact ⟨y,e.mp u⟩
    rintro ⟨x,u⟩; obtain ⟨y,e⟩ := c x; exact ⟨y,e.mp u⟩

theorem Tiny.ordinal {y : U} (h : Tiny n y) {p : Point} (m : p ∈ y.val.pts) :
    p.val < om ^ (n : Ordinal) := by
  rw [R5KFairMobileUnion.digit_iff,h p m]; simp [first]

theorem Tiny.mem {y z : U} (h : Tiny n y) (m : Mem V z y) : Tiny n z := by
  intro p l
  rcases m with m|m
  · have k := head_sub y.val
    cases e : y.val.head with
    | inl i => rw [e] at m; obtain ⟨_,a,_⟩ := m; rw [a] at l; cases l
    | inr q =>
      rw [e] at m k
      have pq : p < q := (show prior z.val q from m) p l
      refine le_antisymm (le_of_not_gt ?_) (first_le _)
      intro r; rw [← h q (k List.mem_cons_self)] at r
      exact pq.not_gt (R5KFairMobileUnion.lower_high r)
  exact h p (kid_sub m l)

theorem diagonal (a : ∀ i, Tiny n (σ i)) (l : List α) :
    ∃ b, Match n b ∧ (∀ i ∈ l, Carries b (σ i) (σ i)) ∧ ∀ i ∈ b, high n i.2 = first := by
  classical
  let s := insert first (l.flatMap fun i => (σ i).val.pts).toFinset
  let t : Pairs := s.image fun p => (p,p)
  have e {p : Point} (h : p ∈ s) : high n p = first := by
    rcases Finset.mem_insert.mp h with rfl|j; exact high_first _
    obtain ⟨i,_,m⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp j)
    exact a i p m
  have key {p : Point} (h : p ∈ s) : p.key.names = [] := by rw [← high_key p n,e h]; rfl
  refine ⟨t,⟨⟨?_,?_⟩,Finset.mem_image_of_mem (fun p => (p,p)) (Finset.mem_insert_self ..),?_,?_⟩,?_,?_⟩
  · intro a j; obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp j; exact fun _ _ => rfl
  · intro a j b m; obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp j; obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp m; rfl
  · intro i j; obtain ⟨p,r,rfl⟩ := Finset.mem_image.mp j; exact key r
  · intro i j; obtain ⟨p,r,rfl⟩ := Finset.mem_image.mp j; exact key r
  · intro i m
    refine ⟨id,fun p h => ?_,Raw.act_eq fun _ _ => rfl⟩
    exact Finset.mem_image_of_mem (fun p => (p,p)) (Finset.mem_insert_of_mem
      (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨i,m,h⟩)))
  intro i j; obtain ⟨p,r,rfl⟩ := Finset.mem_image.mp j; exact e r

/-- Replace the whole finite object, including all nested layers. -/
theorem bounded (a : ∀ i, Tiny n (σ i)) (c : Scope n (.quant false P))
    (h : ¬N.Holds V σ (.quant false P)) : ∃ y, Tiny n y ∧ ¬N.Holds V (R5KLogic.extend σ y) P := by
  rw [N.Holds,if_neg (by decide)] at h
  obtain ⟨x,b⟩ := not_forall.mp h
  rcases c with d|d|⟨_,e,_⟩
  · rw [N.depth] at d
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨s,r,j,u⟩ := diagonal a (N.quant false P).params
      obtain ⟨t,y,sub,m,k,q⟩ := r.extend x
      refine ⟨y,q u,mt (congruent P m (by omega) ?_).mpr b⟩
      rintro (_|i) e; exact k; exact (j i ((N.mem_quant ..).mpr e)).sub sub
  · obtain ⟨i,_,rfl,_⟩ := N.small_quant_iff.mp d
    refine ⟨x,(a i).mem ?_,b⟩
    by_contra l; exact b (.inl l)
  cases e
end R5KFairCutTrace
