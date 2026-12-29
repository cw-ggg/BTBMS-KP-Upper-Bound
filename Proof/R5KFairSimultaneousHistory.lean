import R5KFairAudit
import R5KFairAxioms

/-! A source occurrence has the reversed word of its binary decisions.
The variable map at the occurrence is reconstructed along that same branch. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairSimultaneous
open R5KFairAudit R5KFairAxioms R5KFairCompile R5KLogic R5KLowerGap
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic
open scoped Classical
variable {F : Set Formula} {α : Type} {a c : α} {Γ : List (N α)} {σ : α → Obj}
  {B : Body} {o : OrderD} {ρ : Valuation} {Q : Declared.Order} {w u : World} {i L m : ℕ}
  {A : N Obj}

abbrev Site := List Bool × Formula

noncomputable def sites : {α : Type} → {a c : α} → {Γ : List (N α)} → Tree F a c Γ → List Bool → Finset Site
  | _,_,_,_, .source p _ _ _, r => {(r,p)}
  | _,_,_,_, .weak _ d, r | _,_,_,_, .left d, r | _,_,_,_, .right d, r
  | _,_,_,_, .ex _ d, r | _,_,_,_, .all d, r => sites d r
  | _,_,_,_, .both d e, r | _,_,_,_, .cut _ d e, r => sites d (false::r) ∪ sites e (true::r)
  | _,_,_,_, _,_ => ∅

noncomputable def History (B : Body) (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (i L : ℕ)
    (u : World) (s : Site) (τ : ℕ → Obj) : {α : Type} → {a c : α} → {Γ : List (N α)} →
    Tree F a c Γ → List Bool → (α → Obj) → World → Prop
  | _,_,_,_, @Tree.source _ _ _ _ T p _ _ _, r,σ,w =>
      w = u ∧ s = (r,p) ∧ ∃ θ, T = tr θ true p ∧ τ = σ ∘ θ
  | _,_,_,_, .weak _ d, r,σ,w => Visit B o ρ Q i L d σ w ∧ History B o ρ Q i L u s τ d r σ w
  | _,_,_,_, .both d e, r,σ,w | _,_,_,_, .cut _ d e, r,σ,w =>
      ∃ v f, Step o ρ w v L (L+1+max d.height e.height+1) f ∧
        ((Visit B o ρ Q i L d (shift f ∘ σ) v ∧ History B o ρ Q i L u s τ d (false::r) (shift f ∘ σ) v) ∨
         (Visit B o ρ Q i L e (shift f ∘ σ) v ∧ History B o ρ Q i L u s τ e (true::r) (shift f ∘ σ) v))
  | _,_,_,_, .left d, r,σ,w | _,_,_,_, .right d, r,σ,w | _,_,_,_, .ex _ d, r,σ,w =>
      ∃ v f, Step o ρ w v L (L+1+d.height+1) f ∧ Visit B o ρ Q i L d (shift f ∘ σ) v ∧
        History B o ρ Q i L u s τ d r (shift f ∘ σ) v
  | _,_,_,_, .all d, r,σ,w => ∃ v f x, Step o ρ w v L (L+1+d.height+1) f ∧ Avail v x ∧
        Visit B o ρ Q i L d (extend (shift f ∘ σ) x) v ∧
        History B o ρ Q i L u s τ d r (extend (shift f ∘ σ) x) v
  | _,_,_,_, _,_,_,_ => False

structure Guard (Q : Declared.Order) (F : Set Formula) (u : World) (A : N Obj) : Prop where
  good : A ≠ tr (seed (atom 0) (atom 1)) true Small.good.form
  test : ∀ x, Avail u x → A ≠ tr (Function.update (seed (atom 0) (atom 1)) 2 x) false Small.surjection.form
  root : ∀ (P : N (Option Bool)) x, goal Q = .quant true P → P.SmallN → Avail u x →
    A ≠ P.dual.map (extend initial x)
  source : ∀ p ∈ F, Source.Base p → ∀ τ, Ready u τ → A = tr τ true p → Residual p

/-- A sufficient constraint just on the observed, reachable endpoints of this run. -/
def Clean (B : Body) (o : OrderD) (ρ : Valuation) (Q : Declared.Order)
    (d : Tree F false true [goal Q]) (i L m : ℕ) (w : World) :=
  ∀ u A, Observed B o ρ Q F i L u A → Reach B o ρ Q d i L m w u A → Guard Q F u A

theorem clean (d : Tree F false true [goal Q]) : Clean body o ρ Q d i L m w := by
  rintro u A ⟨_,_,_,_,t⟩ _
  constructor
  · rintro rfl; exact trace_good t
  · rintro x a rfl; exact trace_test a t
  · rintro P x e s a rfl; exact trace_root e s a t
  rintro p _ b τ a rfl; exact classify b a t

structure Data (F : Set Formula) (L : ℕ) (u : World) (A : N Obj) (s : Site) (τ : ℕ → Obj) : Prop where
  mem : s.2 ∈ F
  base : Source.Base s.2
  residual : Residual s.2
  cap : size s.2 ≤ L
  ready : Ready u τ
  eq : A = tr τ true s.2

theorem extract (d : Tree F a c Γ) (guard : Guard Q F u A) (r : List Bool)
    (v : Visit B o ρ Q i L d σ w) (path : Walk B o ρ Q i L u A d σ w) :
    ∃ s ∈ sites d r, ∃ τ, Data F L u A s τ ∧ History B o ρ Q i L u s τ d r σ w := by
  induction d generalizing w r with
  | ident | refl | subst => simp [Walk] at path
  | source p j b inst =>
    rw [Walk] at path
    obtain ⟨rfl,θ,rfl,rfl⟩ := path
    have a : Ready _ (σ ∘ θ) := fun k => v.1.ready (θ k)
    have sz : size p ≤ L := by
      have t := v.1.cap _ List.mem_cons_self
      unfold size
      rw [← N.depth_map θ,tr_map,Function.comp_id]
      exact t
    exact ⟨(r,p),by simp [sites],_,⟨j,b,guard.source _ j b _ a rfl,sz,a,rfl⟩,
      by rw [History]; exact ⟨rfl,rfl,θ,rfl,rfl⟩⟩
  | good =>
    rw [Walk] at path
    exact (guard.good (by rw [path.2,v.1.small,v.1.large])).elim
  | test t =>
    rw [Walk] at path
    obtain ⟨rfl,h⟩ := path
    exact (guard.test _ (v.1.ready t) (by rw [h,v.1.small,v.1.large])).elim
  | weak _ _ ih =>
    rw [Walk] at path
    obtain ⟨s,j,τ,k,h⟩ := ih r path.1 path.2
    exact ⟨s,by rwa [sites],τ,k,by rw [History]; exact ⟨path.1,h⟩⟩
  | both _ _ ih jh | cut _ _ _ ih jh =>
    rw [Walk] at path
    obtain ⟨_,_,step,h|h⟩ := path
    · obtain ⟨s,j,τ,k,t⟩ := ih (false::r) h.1 h.2
      refine ⟨s,by rw [sites]; exact Finset.mem_union_left _ j,τ,k,?_⟩
      rw [History]; exact ⟨_,_,step,.inl ⟨h.1,t⟩⟩
    obtain ⟨s,j,τ,k,t⟩ := jh (true::r) h.1 h.2
    refine ⟨s,by rw [sites]; exact Finset.mem_union_right _ j,τ,k,?_⟩
    rw [History]; exact ⟨_,_,step,.inr ⟨h.1,t⟩⟩
  | left _ ih | right _ ih | ex _ _ ih =>
    rw [Walk] at path
    obtain ⟨_,_,step,h,t⟩ := path
    obtain ⟨s,j,τ,k,e⟩ := ih r h t
    refine ⟨s,by rwa [sites],τ,k,?_⟩
    rw [History]; exact ⟨_,_,step,h,e⟩
  | all _ ih =>
    rw [Walk] at path
    obtain ⟨_,_,_,step,a,h,t⟩ := path
    obtain ⟨s,j,τ,k,e⟩ := ih r h t
    refine ⟨s,by rwa [sites],τ,k,?_⟩
    rw [History]; exact ⟨_,_,_,step,a,h,e⟩
end R5KFairSimultaneous
