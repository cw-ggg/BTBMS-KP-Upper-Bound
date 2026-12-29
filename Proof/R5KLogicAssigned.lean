import R5KLogicGuard

/-! Closing a finite proof under a supported assignment. Heights here are
finite source heights, before the special records and cut reduction. -/
namespace R5KLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Formula Function R4Logic
variable {α U J O : Type} [LinearOrder J] [LinearOrder O] {V : Relation U} {b : U → J}
  {s : J} {ρ : α → U}

def Bound (b : U → J) (s : J) (A : N U) := ∀ x ∈ A.params, b x ≤ s

theorem bound_map (h : ∀ a, b (ρ a) ≤ s) (A : N α) : Bound b s (A.map ρ) := by
  have image {X Y : Type} (f : X → Y) (P : N X) (y : Y) (m : y ∈ (P.map f).params) :
      ∃ x, f x = y := by
    induction P generalizing Y with
    | atom _ _ x z =>
      simp only [N.map,N.params,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl <;> exact ⟨_,rfl⟩
    | bin _ _ _ ih jh =>
      rw [N.map,N.params,List.mem_append] at m
      exact m.elim (ih f y) (jh f y)
    | quant _ _ ih =>
      rw [N.map,N.mem_quant] at m
      obtain ⟨x,e⟩ := ih _ _ m
      cases x with
      | none => cases e
      | some x => exact ⟨x,Option.some.inj e⟩
  intro y m
  obtain ⟨a,rfl⟩ := image _ _ _ m
  exact h a

theorem map_inst (ρ : α → U) (P : N (Option α)) (a : α) :
    (P.inst a).map ρ = (P.map (Option.map ρ)).inst (ρ a) := by
  simp only [N.inst,N.map_map]
  congr 1
  funext i
  cases i <;> rfl

theorem extend_inst (ρ : α → U) (P : N (Option α)) (u : U) :
    P.map (extend ρ u) = (P.map (Option.map ρ)).inst u := by
  rw [N.inst,N.map_map]
  congr 1
  funext i
  cases i <;> rfl

/-- An interpreted source tree. Universal branches alone can increase the
parameter bound, and the same cut and support are used on the two sides. -/
inductive Assigned (V : Relation U) (b : U → J) (m : ℕ) : ℕ → J → List (N U) → Prop where
  | initial {s Γ A} : A ∈ Γ → N.SmallN A → N.Holds V id A → Assigned V b m 0 s Γ
  | ident {s A} : Bound b s A → Assigned V b m 0 s [A,A.dual]
  | source {s σ p} : Source.Base p → (∀ i, p.bound ≤ i → σ i = σ 0) →
      (∀ i, b (σ i) ≤ s) → Assigned V b m 0 s [tr σ true p]
  | weak {s Γ Δ h} : Γ ⊆ Δ → Assigned V b m h s Γ → Assigned V b m (h+1) s Δ
  | both {s Γ A B g h} : Assigned V b m g s (A :: Γ) → Assigned V b m h s (B :: Γ) →
      Assigned V b m (max g h + 1) s (.bin true A B :: Γ)
  | left {s Γ A B h} : Assigned V b m h s (A :: Γ) →
      Assigned V b m (h+1) s (.bin false A B :: Γ)
  | right {s Γ A B h} : Assigned V b m h s (B :: Γ) →
      Assigned V b m (h+1) s (.bin false A B :: Γ)
  | ex {s Γ P h} (u : U) : b u ≤ s → Assigned V b m h s (N.inst P u :: Γ) →
      Assigned V b m (h+1) s (.quant true P :: Γ)
  | all {s Γ P h} : (∀ u, Assigned V b m h (max s (b u)) (N.inst P u :: Γ)) →
      Assigned V b m (h+1) s (.quant false P :: Γ)
  | cut {s Γ g h} (A : N U) : A.rank < m → Bound b s A →
      Assigned V b m g s (A :: Γ) → Assigned V b m h s (A.dual :: Γ) →
      Assigned V b m (max g h + 1) s Γ

private theorem initial_map {m : ℕ} {Γ : List (N α)} {A : N α} (mem : A ∈ Γ)
    (sm : A.SmallN) (h : N.Holds V ρ A) : Assigned V b m 0 s (Γ.map (N.map ρ)) := by
  apply Assigned.initial (List.mem_map_of_mem mem) (sm.map ρ)
  rw [N.holds_map]; exact h

private theorem subst_leaf {m : ℕ} {x y a d e f : α} {i r : Bool}
    (l : Change x y a d) (k : Change x y e f) : Assigned V b m 0 s
    ([.atom false true x y,.atom (!i) r a e,.atom i r d f].map (N.map ρ)) := by
  by_cases h : ρ x = ρ y
  · have same {u v : α} (t : Change x y u v) : ρ u = ρ v := by
      rcases t with rfl|⟨rfl,rfl⟩
      · rfl
      exact h
    by_cases j : N.Holds V ρ (.atom i r d f)
    · exact initial_map (A := .atom i r d f) (by simp) .atom j
    apply initial_map (A := .atom (!i) r a e) (by simp) .atom
    have z := (N.holds_dual ρ (.atom i r d f)).mpr j
    simpa only [N.dual,N.Holds,same l,same k] using z
  exact initial_map (A := .atom false true x y) (by simp) .atom h

variable {F : Set Formula} {w c : α} {Γ : List (N α)} {W C : U} {m : ℕ}

theorem Tree.assign (D : Names V W C O) (birth : Birth V b) (bound : ∀ f, D.RowBound f)
    (d : Tree F w c Γ) (low : d.Below m) (hw : ρ w = W) (hc : ρ c = C)
    (bd : ∀ a, b (ρ a) ≤ s) : Assigned V b m d.height s (Γ.map (N.map ρ)) := by
  induction d generalizing s with
  | ident A =>
    simp only [List.map_cons,List.map_nil,N.map_dual]
    exact .ident (bound_map bd A)
  | refl a => exact initial_map List.mem_cons_self .atom (by exact Eq.refl (ρ a))
  | subst l k => exact subst_leaf l k
  | source p _ base inst =>
    obtain ⟨σ,rfl⟩ := inst
    rw [List.map_cons,List.map_nil,tr_map]
    let τ := fun i => if i < p.bound then ρ (σ i) else ρ (σ 0)
    have same : tr (ρ ∘ σ) true p = tr τ true p :=
      tr_congr _ (fun _ h => (if_pos (Formula.free_lt h)).symm)
    rw [same]
    apply Assigned.source base
    · intro i hi
      simp [τ,not_lt.mpr hi]
    intro i
    unfold τ
    split <;> exact bd _
  | good =>
    exact initial_map List.mem_cons_self (tr_small Small.good.mat _ _)
      (D.leaves ρ hw hc birth bound).1
  | test a =>
    exact initial_map List.mem_cons_self (tr_small Small.surjection.mat _ _)
      ((D.leaves ρ hw hc birth bound).2 a)
  | weak sub _ ih => exact .weak (List.map_subset _ sub) (ih low hw hc bd)
  | both _ _ ih jh => exact .both (ih low.1 hw hc bd) (jh low.2 hw hc bd)
  | left _ ih => exact .left (ih low hw hc bd)
  | right _ ih => exact .right (ih low hw hc bd)
  | ex a _ ih =>
    have t := ih low hw hc bd
    rw [List.map_cons,map_inst] at t
    exact .ex (ρ a) (bd a) t
  | all _ ih =>
    rw [List.map_cons,N.map,Tree.height]
    apply Assigned.all
    intro u
    have hi (a : Option _) : b (extend ρ u a) ≤ max s (b u) := by
      cases a with
      | none => exact le_max_right ..
      | some x => exact (bd x).trans (le_max_left ..)
    have t := ih low hw hc hi
    simp only [List.map_cons,List.map_map,comp_def,N.map_map,extend_inst] at t
    exact t
  | cut A _ _ ih jh =>
    have t := jh low.2.2 hw hc bd
    rw [List.map_cons,N.map_dual] at t
    exact .cut _ (by rw [N.rank_map]; exact low.1) (bound_map bd A) (ih low.2.1 hw hc bd) t
end R5KLogic
