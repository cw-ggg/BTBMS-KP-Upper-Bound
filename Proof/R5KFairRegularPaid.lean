import R5KFairRegularTree
/-! A failing regular collection gives the original, unrelativised negative tag. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairRegular
open R5KFairCompile hiding member
open Function R5KLogic R5KLowerGap R5KFairFamilies
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KLowerRestart.FairRun (X graph)

variable {α : Type} {w : World} {o : OrderD} {ρ : Valuation} {k i L : ℕ} {Q : Declared.Order}
  {q p : Formula} {σ : ℕ → U} {τ : α → U} {A : N α}

theorem Gap.ambient_failure (g : Gap σ q) (m : Matrix true q) (fr : ¬q.free false 3) :
    ¬(Schema.collect q).Real ambient (fun _ => True) (out σ) (fun _ _ => False) := by
  rw [Schema.collect_real m fr]
  have t (x y : U) := small_same m (update (update σ 0 x) 1 y)
  simp only [out,comp_update] at t
  intro h
  have left : ∀ x, Mem ambient x (out σ 2) → ∃ y,
      EdgeCode.Sat ambient q (update (update (out σ) 0 x) 1 y) := by
    intro x a
    obtain ⟨y,k⟩ := g.1 ⟨x,a.1.inv a.2⟩ a.2
    exact ⟨y.val,(t _ _).mpr k⟩
  obtain ⟨z,s⟩ := h left
  have r : Reg z := by
    obtain ⟨x,a,_⟩ := g.2 small
    obtain ⟨_,u,_⟩ := s x.val ⟨(σ 2).property,a⟩
    exact u.1
  obtain ⟨x,a,h'⟩ := g.2 ⟨z,r⟩
  obtain ⟨y,b,e⟩ := s x.val ⟨(σ 2).property,a⟩
  exact h' ⟨_,r.inv b.2⟩ b.2 ((t _ _).mp e)

theorem ready (w : World) (τ : α → U) : Ready w (out τ) := fun i => avail w (τ i).property

theorem fixed_out (g : X → X) (τ : α → U) : shift g ∘ out τ = out τ :=
  funext fun i => fixed_reg g (τ i).property

theorem decide_fixed (l : Lose o ρ w) (pay : Pay w (bank L (k+1))) (d : A.depth ≤ L)
    (b : A.depth < k) (τ : α → U) :
    ∃ v g, Step o ρ w v L k g ∧
      (Yes B o ρ v (A.map (out τ)) ↔ N.Holds ambient (out τ) A) ∧
      (No B o ρ v (A.map (out τ)) ↔ ¬N.Holds ambient (out τ) A) := by
  simpa only [fixed_out] using family.decide_ready (A := A) l pay d b (ready w τ)

theorem paid_gap (g : Gap σ q) (m : Matrix true q) (fr : ¬q.free false 3)
    (l : Lose o ρ w) (pay : Pay w (bank L (k+1))) (d : size (Schema.collect q) ≤ L)
    (b : size (Schema.collect q) < k) :
    ∃ v f, Step o ρ w v L k f ∧ No B o ρ v (tr (out σ) true (Schema.collect q)) ∧
      Trace B o ρ L k v (tr (out σ) true (Schema.collect q)) := by
  let A := R5KLogic.tr id true (Schema.collect q)
  obtain ⟨v,f,t,_,e⟩ := decide_fixed l pay (A := A) d b σ
  have n : No B o ρ v (A.map (out σ)) := by
    apply e.mpr
    unfold A; rw [tr_real (collect_mat m) _ _ (fun _ _ => False),comp_id]
    exact g.ambient_failure m fr
  have r := track A t.lose t.paid d b (ready v σ) n
  simp only [A,tr_map,comp_id] at n r
  exact ⟨v,f,t,n,r⟩

def compileN (σ : ℕ → U) (p : Formula) := (restrictN (R5KLogic.tr id true p)).map (out σ)

theorem compiled (s : Source.Base p) (σ : ℕ → U) (d : 3*size p ≤ L) (b : 3*size p < k)
    (l : Lose o ρ w) (pay : Pay w (bank L k))
    (ok : ∀ q, p = Schema.collect q → Matrix true q → ¬q.free false 3 → ¬Gap σ q) :
    ¬No B o ρ w (compileN σ p) ∧ ¬Trace B o ρ L k w (compileN σ p) := by
  have r : Real σ p := by
    by_contra h
    obtain ⟨q,e,m,f,_,g⟩ := only_collection s h
    exact ok q e m f g
  have t : N.Holds ambient (out σ) (restrictN (R5KLogic.tr id true p)) := by
    rw [holds_restrict,tr_real (matrix s) _ _ (fun _ _ => False),comp_id]
    exact r
  have bound := depth_restrict (R5KLogic.tr id true p)
  exact ⟨family.closed_all (ready w σ) t l pay (bound.trans d) (bound.trans_lt b),
    family.exclude_all (ready w σ) (some_name pay) t⟩

theorem full_induction_paid (σ : ℕ → U) (m : Matrix false p) (fr : ¬p.free false 1)
    (z : Core B o ρ Q i L w) (pay : Pay w (bank L (k+1))) (d : size (Schema.foundation p) ≤ L)
    (b : size (Schema.foundation p) < k) :
    ∃ v f, Step o ρ w v L k f ∧ Core B o ρ Q i L v ∧ Pay v (bank L k) ∧
      Yes B o ρ v (tr (out σ) true (Schema.foundation p)) ∧
      ¬No B o ρ v (tr (out σ) true (Schema.foundation p)) := by
  obtain ⟨v,f,t,e,n⟩ := decide_fixed z.lose pay (A := R5KLogic.tr id true (Schema.foundation p)) d b σ
  have h := family.induction_closed _ m fr (ready v σ) t.lose t.paid d b
  rw [tr_map,comp_id] at e n
  exact ⟨v,f,t,z.move t,t.paid,e.mpr (not_not.mp (fun r => h (n.mpr r))),h⟩

end R5KFairRegular
