import R5KFairCompileNNF

/-! Running the actual finite one-sided tree. Gamma is a list, so
weakening here also handles contraction. No logical leaves remain. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairCompile
open R5KLowerGap R5KLowerRestart.FairRun R5KLogic Tag R5KWorlds
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic

def atom (n : ℕ) : Obj := (n,[])
@[simp] theorem fixed (f : X → X) (n : ℕ) : shift f (atom n) = atom n := rfl

structure Core (B : Body) (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (i L : ℕ)
    (w : World) : Prop where
  lose : Lose o ρ w
  len : 5 ≤ L
  num : H B o ρ w (.num true (.num i))
  bad : H B o ρ w (.num true (NumF.noneLeast Q))

variable {α : Type} {w v : World} {o : OrderD} {ρ : Valuation} {B : Body} {Q : Declared.Order}
  {i L k n : ℕ} {f : X → X} {Γ Δ : List (N α)} {σ : α → Obj} {a c : α} {F : Set Formula}

theorem Core.move (z : Core B o ρ Q i L w) (h : Step o ρ w v L k f) : Core B o ρ Q i L v :=
  ⟨h.lose,z.len,z.num.carry h.toKeep (cheap (Nat.zero_le _) _),
    z.bad.carry h.toKeep (cheap z.len _)⟩

structure State (B : Body) (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (i L : ℕ)
    (w : World) (σ : α → Obj) (a c : α) (Γ : List (N α)) : Prop extends Core B o ρ Q i L w where
  ready : ∀ x, Avail w (σ x)
  small : σ a = atom 0
  large : σ c = atom 1
  cap : ∀ A ∈ Γ, A.depth ≤ L
  no : ∀ A ∈ Γ, No B o ρ w (A.map σ)

theorem State.sub (z : State B o ρ Q i L w σ a c Γ) (s : Δ ⊆ Γ) : State B o ρ Q i L w σ a c Δ :=
  ⟨z.toCore,z.ready,z.small,z.large,fun A h => z.cap A (s h),fun A h => z.no A (s h)⟩

theorem State.move (z : State B o ρ Q i L w σ a c Γ) (h : Step o ρ w v L k f) :
    State B o ρ Q i L v (shift f ∘ σ) a c Γ := by
  refine ⟨z.toCore.move h,fun x => available h.toKeep (z.ready x),by simp [z.small],
    by simp [z.large],z.cap,?_⟩
  intro A m
  have t := H.carry (z.no _ m) h.toKeep (cheap (by simp only [depth,N.depth_dual,N.depth_map]; exact z.cap A m) _)
  simpa only [R5KFairCompile.move,N.map_dual,N.map_map] using t

theorem State.cons {A : N α} (z : State B o ρ Q i L w σ a c Γ) (d : A.depth ≤ L)
    (h : No B o ρ w (A.map σ)) : State B o ρ Q i L w σ a c (A :: Γ) := by
  refine ⟨z.toCore,z.ready,z.small,z.large,?_,?_⟩
  · intro t m; rcases List.mem_cons.mp m with rfl|m; exact d; exact z.cap _ m
  intro t m; rcases List.mem_cons.mp m with rfl|m; exact h; exact z.no _ m

theorem State.tail {A : N α} (z : State B o ρ Q i L w σ a c (A :: Γ)) :
    State B o ρ Q i L w σ a c Γ := z.sub (fun _ h => List.mem_cons_of_mem _ h)

theorem State.eigen (z : State B o ρ Q i L w σ a c Γ) (u : Obj) (h : Avail w u) :
    State B o ρ Q i L w (extend σ u) (some a) (some c) (Γ.map (N.map some)) := by
  refine ⟨z.toCore,?_,z.small,z.large,?_,?_⟩
  · intro x; cases x with
    | none => exact h
    | some y => exact z.ready y
  · intro A m; obtain ⟨A,r,rfl⟩ := List.mem_map.mp m; rw [N.depth_map]; exact z.cap _ r
  intro A m; obtain ⟨A,r,rfl⟩ := List.mem_map.mp m; rw [N.map_map]; exact z.no _ r

inductive Leaf (F : Set Formula) (B : Body) (o : OrderD) (ρ : Valuation) (w : World) : Prop where
  | source (p : Formula) : p ∈ F → Source.Base p → ∀ τ : ℕ → Obj, (∀ j, Avail w (τ j)) →
      No B o ρ w (tr τ true p) → Leaf F B o ρ w
  | good : No B o ρ w (tr (seed (atom 0) (atom 1)) true Small.good.form) → Leaf F B o ρ w
  | test (u : Obj) : Avail w u → Yes B o ρ w
      (tr (Function.update (seed (atom 0) (atom 1)) 2 u) true Small.surjection.form) → Leaf F B o ρ w

theorem seed_map (σ : α → Obj) (a c : α) : σ ∘ seed a c = seed (σ a) (σ c) := by
  funext j; by_cases h : j = 1 <;> simp [seed,h]

theorem run (d : Tree F a c Γ) (cut : d.cuts ≤ L) (z : State B o ρ Q i L w σ a c Γ)
    (paid : Pay w (bank L (n+d.height+1))) :
    ∃ v, Core B o ρ Q i L v ∧ Pay v (bank L n) ∧ Leaf F B o ρ v := by
  induction d generalizing w with
  | ident A =>
    have x := z.no _ List.mem_cons_self
    have y := z.no _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [N.map_dual] at y
    exact (conflict z.lose x y).elim
  | refl a => exact (noRefl z.lose paid (x := σ a) (B := B) (z.no _ List.mem_cons_self)).elim
  | @subst α _ _ x y a b d e s r left right =>
    have eq := equality (B := B) z.lose (z.ready x) (z.ready y) (z.no _ List.mem_cons_self)
    have same {a b : α} (h : Change x y a b) : σ a = σ b := by
      rcases h with rfl|⟨rfl,rfl⟩; rfl; exact eq
    have l := z.no _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have t := z.no _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [N.map,No,N.dual,Bool.not_not,same left,same right] at l t
    exact (conflict z.lose l t).elim
  | source p mem base inst =>
    obtain ⟨τ,rfl⟩ := inst
    have h := z.no _ List.mem_cons_self
    rw [tr_map] at h
    exact ⟨w,z.toCore,paid.lower (by unfold bank; omega),.source p mem base _ (fun j => z.ready (τ j)) h⟩
  | good =>
    have h := z.no _ List.mem_cons_self
    rw [tr_map,seed_map,z.small,z.large] at h
    exact ⟨w,z.toCore,paid.lower (by unfold bank; omega),.good h⟩
  | test t =>
    have h := z.no _ List.mem_cons_self
    rw [tr_map,Function.comp_update,seed_map,z.small,z.large,No,tr_dual] at h
    exact ⟨w,z.toCore,paid.lower (by unfold bank; omega),.test _ (z.ready t) h⟩
  | weak sub _ ih =>
    rw [Tree.height] at paid
    exact ih cut (z.sub sub) (paid.lower (by unfold bank; omega))
  | both _ _ ih jh =>
    rw [Tree.height] at paid
    rw [Tree.cuts] at cut
    have d := z.cap _ List.mem_cons_self
    have t := z.no _ List.mem_cons_self
    rw [N.map] at t
    obtain ⟨_,_,s,e|e⟩ := splitAnd z.lose paid t (by simpa only [N.depth,N.depth_map] using d)
    · rw [N.depth] at d
      rw [N.map_map] at e
      exact ih (by omega) ((z.tail.move s).cons (by omega) e) (s.paid.lower (by unfold bank; omega))
    rw [N.depth] at d
    rw [N.map_map] at e
    exact jh (by omega) ((z.tail.move s).cons (by omega) e) (s.paid.lower (by unfold bank; omega))
  | left _ ih =>
    rw [Tree.height] at paid
    have d := z.cap _ List.mem_cons_self
    have t := z.no _ List.mem_cons_self
    rw [N.map] at t
    obtain ⟨_,_,s,e⟩ := useOr z.lose paid t (by simpa only [N.depth,N.depth_map] using d) (.inl rfl)
    rw [N.depth] at d
    rw [N.map_map] at e
    exact ih cut ((z.tail.move s).cons (by omega) e) (s.paid.lower (by unfold bank; omega))
  | right _ ih =>
    rw [Tree.height] at paid
    have d := z.cap _ List.mem_cons_self
    have t := z.no _ List.mem_cons_self
    rw [N.map] at t
    obtain ⟨_,_,s,e⟩ := useOr z.lose paid t (by simpa only [N.depth,N.depth_map] using d) (.inr rfl)
    rw [N.depth] at d
    rw [N.map_map] at e
    exact ih cut ((z.tail.move s).cons (by omega) e) (s.paid.lower (by unfold bank; omega))
  | ex x _ ih =>
    rw [Tree.height] at paid
    have d := z.cap _ List.mem_cons_self
    have t := z.no _ List.mem_cons_self
    rw [N.map] at t
    obtain ⟨_,_,s,e⟩ := useEx z.lose paid t (by simpa only [N.depth,N.depth_map] using d) (z.ready x)
    rw [N.depth] at d
    rw [← map_inst,N.map_map] at e
    exact ih cut ((z.tail.move s).cons (by rw [N.inst,N.depth_map]; omega) e)
      (s.paid.lower (by unfold bank; omega))
  | all _ ih =>
    rw [Tree.height] at paid
    have d := z.cap _ List.mem_cons_self
    have t := z.no _ List.mem_cons_self
    rw [N.map] at t
    obtain ⟨_,_,s,u,m,e⟩ := splitForall z.lose paid t (by simpa only [N.depth,N.depth_map] using d)
    rw [N.depth] at d
    rw [N.map_map,Option.map_comp_map,← extend_inst] at e
    exact ih cut (((z.tail.move s).eigen u m).cons (by omega) e)
      (s.paid.lower (by unfold bank; omega))
  | @cut _ _ _ _ A _ _ ih jh =>
    rw [Tree.height] at paid
    rw [Tree.cuts] at cut
    obtain ⟨_,_,s,e|e⟩ := decideN B z.lose paid (A := A.map σ) (by rw [N.depth_map]; omega)
    · rw [N.map_map] at e
      apply jh (by omega) ((z.move s).cons (by rw [N.depth_dual]; omega) ?_)
        (s.paid.lower (by unfold bank; omega))
      rwa [No,N.map_dual,N.dual_dual]
    rw [N.map_map] at e
    exact ih (by omega) ((z.move s).cons (by omega) e) (s.paid.lower (by unfold bank; omega))

#print axioms run
end R5KFairCompile
