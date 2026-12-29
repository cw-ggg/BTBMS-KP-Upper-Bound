import R5KFairMobilePairsDelete
set_option autoImplicit false
noncomputable section
namespace R5KFairMobilePairs
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobile Point
open R5KLowerRestart.FairRun (X)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded

open R5KLowerRestart.FairRun (graph)

variable {w : World} {o : OrderD} {ρ : Valuation} {Q : Declared.Order} {i L k : ℕ}
  {τ : ℕ → Obj} {σ : ℕ → U} {p : Formula}

theorem decided (src : Source.Base p) (z : Core body o ρ Q i L w)
    (pay : Pay w (bank L (k+1))) (d : size p ≤ L) (b : size p < k)
    (a : ∀ j, Avail w (τ j)) :
    ∃ v f, Step o ρ w v L k f ∧ Core body o ρ Q i L v ∧ Pay v (bank L k) ∧
      ∀ σ, Link k w (tr id true p).params σ τ →
        (Yes body o ρ v (tr (shift f ∘ τ) true p) ↔ Real σ p) ∧
        (No body o ρ v (tr (shift f ∘ τ) true p) ↔ ¬Real σ p) := by
  let A := tr id true p
  obtain ⟨v,f,t,h⟩ := decideN body z.lose pay (A := A.map τ) (by rw [N.depth_map]; exact d)
  rw [N.map_map] at h
  refine ⟨v,f,t,z.move t,t.paid,fun σ j => ?_⟩
  have m : N.Holds V σ A ↔ Real σ p := by
    unfold A; rw [tr_real (R5KFairRegular.matrix src) _ _ (fun _ _ => False),comp_id]
  have a' (i) : Avail v ((shift f ∘ τ) i) := available t.toKeep (a i)
  have y : Yes body o ρ v (A.map (shift f ∘ τ)) → Real σ p := by
    intro yes
    by_contra no
    have e := (N.holds_dual σ A).mpr (mt m.mp no)
    apply closed (A := A.dual) a' (by rw [N.params_dual]; exact j.move t.toKeep) e t.lose t.paid (by rw [N.depth_dual]; exact d)
      (by rw [N.depth_dual]; exact b)
    rwa [No,N.map_dual,N.dual_dual]
  have n : No body o ρ v (A.map (shift f ∘ τ)) → ¬Real σ p :=
    fun no r => closed a' (j.move t.toKeep) (m.mpr r) t.lose t.paid d b no
  simp only [A,tr_map,comp_id] at h y n
  exact ⟨⟨y,fun r => h.resolve_right (fun a => n a r)⟩,⟨n,fun r => h.resolve_left (mt y r)⟩⟩

open Raw

def insideLayer (τ : ℕ → Obj) := ∃ p, (read (τ 1)).head = .inr p ∧ prior (read (τ 4)) p

theorem link_delete (h : Link k w (tr id true deletion).params σ τ) :
    ¬Real σ deletion ↔ insideLayer τ := by
  obtain ⟨s,b,r⟩ := h
  obtain ⟨g,m,d⟩ := isoPt b.toFit
  have a (j : ℕ) (v : j ∈ (tr id true deletion).params) :
      onPts (src s) (σ j).val ∧ act g (σ j).val = read (τ j) := by
    obtain ⟨_,t,e⟩ := r j v
    exact ⟨fun _ n => ⟨_,t _ n⟩,(act_ext (fun _ n => d _ _ (t _ n))).trans e⟩
  obtain ⟨i,h⟩ := a 1 (by decide)
  obtain ⟨j,l⟩ := a 4 (by decide)
  rw [show (¬Real σ deletion) ↔ _ from sep_iff delete_free,missing_delete,delete_iff,
    insideLayer,← h,← l]
  have eq := congrArg (act g) (pack_self (σ 1).val).symm
  rw [act_pack] at eq
  rw [eq,head_pack]
  have t := within_act m j i.hd
  cases e : (σ 1).val.head with
  | inl => simp
  | inr p => rw [e] at t; simpa [within] using t.symm

theorem delete_paid (z : Core body o ρ Q i L w) (pay : Pay w (bank L (k+1)))
    (d : size deletion ≤ L) (b : size deletion < k) (a : ∀ j, Avail w (τ j)) :
    ∃ v f, Step o ρ w v L k f ∧ Core body o ρ Q i L v ∧ Pay v (bank L k) ∧
      (Yes body o ρ v (tr (shift f ∘ τ) true deletion) ↔ ¬insideLayer τ) ∧
      (No body o ρ v (tr (shift f ∘ τ) true deletion) ↔ insideLayer τ) := by
  obtain ⟨v,f,t,c,p,r⟩ := decided delete_src z pay d b a
  obtain ⟨σ,h⟩ := link w (tr id true deletion).params τ a k
  rw [← link_delete h,not_not]
  exact ⟨v,f,t,c,p,r σ h⟩
end R5KFairMobilePairs
