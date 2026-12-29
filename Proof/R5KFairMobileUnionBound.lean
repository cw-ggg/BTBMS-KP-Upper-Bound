import R5KFairMobileUnionRigid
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

/-- After deleting L digits, the high part is at most the number t. -/
def Limited (L t : ℕ) (σ : α → U) :=
  ∀ j n, σ j = extra n → high L ⟨⟨[]⟩,n⟩ ≤ first.push t

theorem Limited.more (a : Limited L k σ) (l : k ≤ q) : Limited L q σ := by
  intro j n e
  apply (a j n e).trans
  rcases l.lt_or_eq with h|rfl
  · exact (push_lt.mpr (.inr ⟨rfl,h⟩)).le
  exact le_rfl

theorem Limited.short (a : Limited L k σ) (j : α) : Short (L+1) (σ j) := by
  intro n e
  apply le_antisymm _ (first_le _)
  by_contra! l
  have cmp := a j n e
  have t : first.push k < high L ⟨⟨[]⟩,n⟩ := by
    rw [← pop_push first k] at l
    rw [high_succ] at l
    have y := (push_lt (i := k) (j := (high L ⟨⟨[]⟩,n⟩).digit)).mpr (.inl l)
    rwa [pop_push,push_pop] at y
  exact t.not_ge cmp

theorem lower_high {p t : Point} (e : high L p < high L t) : p < t := by
  induction L with
  | zero => exact e
  | succ L ih => exact ih ((split_lt ..).mpr (.inl e))

def ptr : U → Point := Sum.elim (fun _ => first) fun n => ⟨⟨[]⟩,n⟩

theorem Limited.replace (b : Limited L k σ) (l : List (Option α)) (w : World)
    (h : first.push (k+1) < high L (⟨⟨[]⟩,n⟩ : Point)) :
    ∃ i, Mem V (extra i) (extra n) ∧ Link L w l (R5KLogic.extend σ (extra i))
      (code (R5KLogic.extend σ (extra n))) := by
  classical
  let p : Point := ⟨⟨[]⟩,n⟩
  obtain ⟨y,e,dig⟩ := paste p (first.push (k+1)) L
  have y0 : y.key.names = [] := by rw [← high_key y L,e]; rfl
  let T := insert first ((l.filterMap id).map (ptr ∘ σ)).toFinset
  let B := T.image fun x => (x,x)
  have old {a : Point} (j : a ∈ T) : a.key.names = [] ∧ high L a < high L y := by
    have top : high L a ≤ first.push k ∧ a.key.names = [] := by
      rcases Finset.mem_insert.mp j with rfl|j
      · rw [high_first]; exact ⟨first_le _,rfl⟩
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp j)
      rw [comp_apply]; cases t : σ z with
      | inl => change high L first ≤ _ ∧ _; rw [high_first]; exact ⟨first_le _,rfl⟩
      | inr i => exact ⟨b z i t,rfl⟩
    exact ⟨top.2,top.1.trans_lt (by rw [e]; exact push_lt.mpr (.inr ⟨rfl,Nat.lt_succ_self _⟩))⟩
  have yp : high L y < high L p := e.trans_lt h
  refine ⟨y.num,?_,insert (y,p) B,⟨⟨?_,?_⟩,?_,?_,?_⟩,?_⟩
  · change (⟨⟨[]⟩,y.num⟩ : Point) < p
    rw [← y0]; exact lower_high yp
  · intro a m; rcases Finset.mem_insert.mp m with rfl|m
    · exact fun i l => (dig i l).symm
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp m; exact fun _ _ => rfl
  · intro a m c j
    rcases Finset.mem_insert.mp m with rfl|m <;> rcases Finset.mem_insert.mp j with rfl|j
    · simp
    · obtain ⟨t,g,rfl⟩ := Finset.mem_image.mp j
      exact iff_of_false (old g).2.not_gt ((old g).2.trans yp).not_gt
    · obtain ⟨t,g,rfl⟩ := Finset.mem_image.mp m
      exact iff_of_true (old g).2 ((old g).2.trans yp)
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp m; obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp j; rfl
  · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun a => (a,a)) (Finset.mem_insert_self ..))
  · intro a m; rcases Finset.mem_insert.mp m with rfl|m; exact y0
    obtain ⟨_,j,rfl⟩ := Finset.mem_image.mp m; exact (old j).1
  · intro a m; rcases Finset.mem_insert.mp m with rfl|m; intro _ j; cases j
    obtain ⟨t,j,rfl⟩ := Finset.mem_image.mp m; change usable w t.key; simp [usable,(old j).1]
  intro j m
  rw [code,← encode_embed,decode_encode]
  cases j with
  | none =>
    change ((⟨⟨[]⟩,y.num⟩ : Point),p) ∈ insert (y,p) B
    rw [← y0]; exact Finset.mem_insert_self ..
  | some j =>
    have r : ptr (σ j) ∈ T := Finset.mem_insert_of_mem (List.mem_toFinset.mpr
      (List.mem_map_of_mem (f := ptr ∘ σ) (List.mem_filterMap.mpr ⟨some j,m,rfl⟩)))
    change Aligns _ (σ j) (embed (σ j))
    generalize σ j = z at r ⊢; cases z with
    | inl => rfl
    | inr i =>
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun a => (a,a)) r)


/-- The goal may have arbitrary depth. Only descendants of a cut can
introduce an unguarded universal. -/
def Scope (K : ℕ) (A : N α) := A.depth ≤ K ∨ A.SmallN ∨
  ∃ P, A = .quant true P ∧ P.SmallN

variable {K : ℕ} {P : N (Option α)}

theorem Scope.map {β : Type} (h : Scope K A) (f : α → β) : Scope K (A.map f) := by
  rcases h with a|a|⟨P,rfl,m⟩
  · exact .inl (by rwa [N.depth_map])
  · exact .inr (.inl (a.map _))
  exact .inr (.inr ⟨_,rfl,m.map _⟩)

theorem Scope.bin {B : N α} {b : Bool} (h : Scope K (.bin b A B)) : Scope K A ∧ Scope K B := by
  rcases h with a|a|⟨_,e,_⟩
  · rw [N.depth] at a; exact ⟨.inl (by omega),.inl (by omega)⟩
  · obtain ⟨l,r⟩ := N.small_bin_iff.mp a; exact ⟨.inr (.inl l),.inr (.inl r)⟩
  cases e

theorem Scope.quant {b : Bool} (h : Scope K (.quant b P)) : Scope K P := by
  rcases h with a|a|⟨_,e,t⟩
  · rw [N.depth] at a; exact .inl (by omega)
  · obtain ⟨_,_,rfl,t⟩ := N.small_quant_iff.mp a; exact .inr (.inl (.bin .atom t))
  cases e; exact .inr (.inl t)

theorem Limited.eigen {y : U} (b : Limited K k σ)
    (j : Same o ρ Q i L m v) (l : K ≤ L) (c : Scope K (.quant false P)) (a : First σ P y) :
    Limited K (k+1) (R5KLogic.extend σ y) := by
  rintro (_|u) n e
  · change y = extra n at e; subst y
    by_contra! h
    rcases c with c|c|⟨_,bad,_⟩
    · rw [N.depth] at c
      obtain ⟨z,r,t⟩ := b.replace P.params v h
      exact closed (L := L) (ready v _) t (a.2 _ r) (j.common.2 body).lose
        (j.common.1.lower (by unfold bank fuel; omega)) (by omega) c (j.diagram.negative (by omega) a.1)
    · obtain ⟨x,_,rfl,_⟩ := N.small_quant_iff.mp c
      apply a.1; left; change ¬ Mem V (extra n) (σ x)
      cases t : σ x with
      | inl => exact id
      | inr i =>
        have lt := (b.more (Nat.le_succ k) x i t).trans_lt h
        exact (lower_high lt).not_gt
    cases bad
  exact b.more (Nat.le_succ k) u n e

/-- The bound counts nodes in the original tree. It does not use the
payment, the width, or the depth of the root formula. -/
theorem limited_path {e : Tree F a c Γ} (j : Same o ρ Q i L m v) (l : K ≤ L)
    (a : Chosen s η e r σ) (b : Limited K k σ) (cap : ∀ A ∈ Γ, Scope K A) (cut : e.cuts ≤ K) :
    Limited K (k+e.height) η := by
  induction e generalizing k r with
  | ident | refl | subst | good | test => simp [Chosen] at a
  | source =>
    rw [Chosen,Path] at a; obtain ⟨_,_,θ,_,rfl⟩ := a
    exact fun i => b (θ i)
  | weak sub d ih =>
    rw [Chosen] at a; rw [Tree.height]
    exact (ih a.2 b (fun _ m => cap _ (sub m)) cut).more (by omega)
  | both d e ih jh | cut _ d e ih jh =>
    rw [Chosen] at a; rw [Tree.height]; rw [Tree.cuts] at cut
    rcases a.2 with t|t
    · apply (ih t b _ (by omega)).more (by omega)
      intro A m; rcases List.mem_cons.mp m with rfl|m
      · first | exact (cap _ List.mem_cons_self).bin.1 | exact .inl (by omega)
      first | exact cap _ (List.mem_cons_of_mem _ m) | exact cap _ m
    apply (jh t b _ (by omega)).more (by omega)
    intro A m; rcases List.mem_cons.mp m with rfl|m
    · first | exact (cap _ List.mem_cons_self).bin.2 | exact .inl (by rw [N.depth_dual]; omega)
    first | exact cap _ (List.mem_cons_of_mem _ m) | exact cap _ m
  | left d ih | right d ih | ex _ d ih =>
    rw [Chosen] at a; rw [Tree.height]
    apply (ih a.2 b _ cut).more (by omega)
    intro A m; rcases List.mem_cons.mp m with rfl|m
    · have h := cap _ List.mem_cons_self
      first | exact h.bin.1 | exact h.bin.2 | exact h.quant.map _
    exact cap _ (List.mem_cons_of_mem _ m)
  | all d ih =>
    rw [Chosen] at a; rw [Tree.height]
    have h := cap _ List.mem_cons_self
    obtain ⟨y,f,t⟩ := a.2
    apply (ih t (b.eigen j l h f) _ cut).more (by omega)
    intro A m; rcases List.mem_cons.mp m with rfl|m
    · exact h.quant
    obtain ⟨D,g,rfl⟩ := List.mem_map.mp m
    exact (cap _ (List.mem_cons_of_mem _ g)).map _

theorem chosen_bound (j : Same o ρ Q i L m v) (cut : d.cuts < m)
    (a : Chosen s η d [] init) : Limited d.cuts d.height η := by
  have w := j.width; unfold R5KFairCompile.width at w
  have b : Limited d.cuts 0 init := by intro i n e; cases i <;> cases e
  have cap : ∀ A ∈ [goal Q], Scope d.cuts A := by
    intro D t; obtain rfl := List.mem_singleton.mp t
    exact .inr (.inr (goal_form Q))
  simpa using limited_path j (by omega : d.cuts ≤ L) a b cap le_rfl

theorem Limited.ordinal (b : Limited K k σ) {j : α} (e : σ j = extra n) :
    value n < om ^ ((K+1 : ℕ) : Ordinal) := by
  apply (digit_iff (K+1) ⟨⟨[]⟩,n⟩).mpr
  rw [b.short j n e]; simp [first]
end R5KFairMobileUnion
