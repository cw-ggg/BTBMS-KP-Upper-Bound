import R5KFairMobilePairsTree
set_option autoImplicit false
noncomputable section
namespace R5KFairMobilePairs
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobile Point
open R5KLowerRestart.FairRun (X)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded

open R5KFairOrdinal (Used)

variable {w : World} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {i L : ℕ} {p : Formula} {τ : ℕ → Obj} {u : ℕ → U}

theorem source_paid (z : Core body o ρ Q i L w) (pay : Pay w (bank L (reserve L+1)))
    (src : Source.Base p) (d : size p ≤ L) (av : ∀ j, Avail w (τ j)) :
    ∃ v f, Step o ρ w v L (reserve L) f ∧ Core body o ρ Q i L v ∧ Pay v (bank L (reserve L)) ∧
      ((Yes body o ρ v (tr (shift f ∘ τ) true p) ∧ ¬No body o ρ v (tr (shift f ∘ τ) true p)) ∨
        ∃ σ, Result o ρ Q i L v p (shift f ∘ τ) σ) := by
  obtain ⟨v,f,t,h⟩ := decideN body z.lose pay (A := tr τ true p) (by rwa [depth_tr])
  rw [tr_map] at h
  refine ⟨v,f,t,z.move t,t.paid,?_⟩
  rcases h with h|h
  · exact .inl ⟨h,fun n => conflict t.lose h n⟩
  have a (j) : Avail v ((shift f ∘ τ) j) := available t.toKeep (av j)
  have b : size p < reserve L := by unfold reserve; omega
  obtain ⟨σ,j,g⟩ := classify src t.lose t.paid d b (by unfold reserve; omega) a h
  refine .inr ⟨σ,z.move t,t.paid,src,d,a,h,?_,j,g⟩
  simpa only [tr_map,comp_id] using track (tr id true p) t.lose t.paid d b a
    (by rw [tr_map,comp_id]; exact h)

theorem source_yes (z : Core body o ρ Q i L w) (pay : Pay w (bank L (reserve L+1)))
    (src : Source.Base p) (d : size p ≤ L) (av : ∀ j, Avail w (τ j))
    (other : ∀ q, Matrix true q → ¬q.free false 2 → p ≠ .ex 2 (Source.sep q)) :
    ∃ v f, Step o ρ w v L (reserve L) f ∧ Core body o ρ Q i L v ∧ Pay v (bank L (reserve L)) ∧
      Yes body o ρ v (tr (shift f ∘ τ) true p) ∧ ¬No body o ρ v (tr (shift f ∘ τ) true p) := by
  obtain ⟨v,f,t,c,b,h⟩ := source_paid z pay src d av
  refine ⟨v,f,t,c,b,h.resolve_right ?_⟩
  rintro ⟨σ,r⟩
  cases r.badSource with | sep q m a _ => exact other q m a rfl

theorem Result.usedExtra (r : Result o ρ Q i L w p τ u) :
    ∃ j ∈ (tr id true p).params, (read (τ j)).pts ≠ [] := by
  classical
  let A := tr id true p
  obtain ⟨s,b,t⟩ := r.matched
  by_contra! no
  let σ (j : ℕ) := if j ∈ A.params then u j else base 0
  have basic : ∀ j, Basic (σ j) := by
    intro j
    by_cases e : j ∈ A.params
    · rw [show σ j = u j from if_pos e]
      obtain ⟨g,_,h⟩ := t _ e
      have q := no j e
      rw [← h,Raw.pts_act,List.map_eq_nil_iff] at q
      obtain ⟨i,m⟩ := (Raw.pure_iff (u j).property.1).mp q
      exact ⟨i,Subtype.ext m⟩
    exact ⟨0,if_neg e⟩
  have j : Link (reserve L) w A.params σ τ := by
    refine ⟨s,b,fun k e => ?_⟩; rw [show σ k = u k from if_pos e]; exact t k e
  have h : Real σ p := by
    cases r.badSource with | sep _ m f _ => exact basic_sep m f basic
  have a : N.Holds V σ A := by
    unfold A; rw [tr_real (R5KFairRegular.matrix r.src) _ _ (fun _ _ => False),comp_id]; exact h
  apply closed r.avail j a r.lose r.paid r.small (by unfold A reserve; rw [depth_tr]; have := r.small; omega)
  unfold A; rw [tr_map,comp_id]; exact r.neg
end R5KFairMobilePairs
