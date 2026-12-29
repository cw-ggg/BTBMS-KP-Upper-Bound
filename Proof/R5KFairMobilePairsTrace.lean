import R5KFairMobilePairsBody
set_option autoImplicit false
noncomputable section
namespace R5KFairMobilePairs
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobile Point
open R5KLowerRestart.FairRun (X)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded

variable {α : Type} {n k L : ℕ} {w v : World} {f : X → X} {s : Pairs} {A : N α}
  {l r : List α} {σ : α → U} {τ : α → Obj} {o : OrderD} {ρ : Valuation}

def Link (n : ℕ) (w : World) (l : List α) (σ : α → U) (τ : α → Obj) :=
  ∃ s, Board n w s ∧ ∀ i ∈ l, Aligns s (σ i) (read (τ i))

theorem Link.move (j : Link n w l σ τ) (t : Keep w v k f) : Link n v l σ (shift f ∘ τ) := by
  obtain ⟨_,b,h⟩ := j; exact ⟨_,b.move t,fun i m => (h i m).move t ((h i m).avail b)⟩

theorem Link.next (j : Link (n+1) w l σ τ) (m : r ⊆ l) : Link n w r σ τ := by
  obtain ⟨_,b,h⟩ := j; exact ⟨_,b.down,fun i e => h i (m e)⟩

theorem link (w : World) (l : List α) (τ : α → Obj) (a : ∀ i, Avail w (τ i)) (n : ℕ) :
    ∃ σ, Link n w l σ τ := by
  classical
  induction l generalizing n with
  | nil => exact ⟨fun _ => ⟨_,Raw.base_ok 0⟩,_,startBoard n w,by simp⟩
  | cons i l ih =>
    obtain ⟨σ,s,b,h⟩ := ih (n+1)
    obtain ⟨u,t,e,b',d⟩ := back b (a i)
    refine ⟨update σ i u,t,b',fun j m => ?_⟩
    by_cases eq : j = i
    · simpa only [eq,update_self] using d
    rw [update_of_ne eq]
    exact (h j ((List.mem_cons.mp m).resolve_left eq)).sub e

theorem exclude (j : Link k w A.params σ τ) (h : N.Holds V σ A) :
    ¬Trace body o ρ L k w (A.map τ) := by
  induction k generalizing α w with
  | zero => simp [Trace]
  | succ k ih =>
    intro t
    cases A with
    | atom a e x y =>
      rw [N.map] at t
      have same {v : World} {f : X → X} {n : ℕ} (p : Keep w v n f) :
          Mem V (σ x) (σ y) ↔ body v (H body o ρ v) (shift f (τ x)) (shift f (τ y)) := by
        obtain ⟨_,b,h⟩ := j.move p
        exact (atomic b (h x List.mem_cons_self) (h y (List.mem_cons_of_mem _ List.mem_cons_self))).2
      obtain ⟨_,b,h'⟩ := j
      have eq := (atomic b (h' x List.mem_cons_self) (h' y (List.mem_cons_of_mem _ List.mem_cons_self))).1
      cases e <;> cases a
      · obtain ⟨_,_,p,_,_,m⟩ := t; exact h ((same p).mpr m)
      · obtain ⟨_,_,p,m⟩ := t; exact m ((same p.toKeep).mp h)
      · rw [Trace] at t; exact h (eq.mpr t)
      rw [Trace] at t; exact t (eq.mp h)
    | bin a D C =>
      have go {Z : N α} (sub : Z.params ⊆ (N.bin a D C).params) (u : N.Holds V σ Z)
          {v : World} {f : X → X} (p : Step o ρ w v L k f) :
          ¬Trace body o ρ L k v ((Z.map τ).map (shift f)) := by
        rw [N.map_map]; exact ih ((j.next sub).move p.toKeep) u
      rw [N.map] at t
      cases a
      · rw [Trace] at t
        change N.Holds V σ D ∨ N.Holds V σ C at h
        rcases h with h|h
        · obtain ⟨_,_,p,m⟩ := t _ (.inl rfl); exact go (by simp [N.params]) h p m
        obtain ⟨_,_,p,m⟩ := t _ (.inr rfl); exact go (by simp [N.params]) h p m
      obtain ⟨_,_,p,m|m⟩ := t
      · exact go (by simp [N.params]) h.1 p m
      exact go (by simp [N.params]) h.2 p m
    | quant a P =>
      rw [N.map] at t
      cases a
      · obtain ⟨_,_,x,p,m,r⟩ := t
        rw [N.map_map,Option.map_comp_map,← extend_inst] at r
        obtain ⟨_,b,h'⟩ := j.move p.toKeep
        obtain ⟨u,_,sub,d,e⟩ := back b m
        apply ih _ (h u) r
        refine ⟨_,d,?_⟩
        rintro (_|i) l
        · exact e
        exact (h' i ((N.mem_quant ..).mpr l)).sub sub
      obtain ⟨u,r⟩ := h
      obtain ⟨_,b,h'⟩ := j
      obtain ⟨x,_,a,sub,d,e⟩ := forth b u
      have j' : Link k w P.params (extend σ u) (extend τ x) := by
        refine ⟨_,d,?_⟩
        rintro (_|i) l
        · exact e
        exact (h' i ((N.mem_quant ..).mpr l)).sub sub
      rw [Trace] at t
      obtain ⟨_,_,p,m⟩ := t x a
      rw [← extend_inst,N.map_map] at m
      exact ih (j'.move p.toKeep) r m

theorem closed (a : ∀ i, Avail w (τ i)) (j : Link k w A.params σ τ) (h : N.Holds V σ A)
    (l : Lose o ρ w) (pay : Pay w (bank L k)) (d : A.depth ≤ L) (b : A.depth < k) :
    ¬No body o ρ w (A.map τ) := fun n => exclude j h (track _ l pay d b a n)

theorem no_neg (p : Formula) {τ : ℕ → Obj} (a : ∀ i, Avail w (τ i))
    (h : ∀ σ, Link k w (tr id true p).params σ τ → N.Holds V σ (tr id true p))
    (l : Lose o ρ w) (pay : Pay w (bank L k)) (d : size p ≤ L) (b : size p < k) :
    ¬No body o ρ w (tr τ true p) := by
  obtain ⟨σ,j⟩ := link w _ τ a k
  simpa only [tr_map,comp_id] using closed a j (h σ j) l pay d b
end R5KFairMobilePairs
