import R5KFairMobilePairsPaid
set_option autoImplicit false
noncomputable section
namespace R5KFairMobilePairs
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobile Point
open R5KLowerRestart.FairRun (X)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded

open R5KLowerRestart.FairRun (graph)

variable {α : Type} {k i L : ℕ} {w : World} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {σ : ℕ → U} {p : Formula}

def fixedFiber (x : U) : Fiber [] := ⟨x.val,x.property.1,by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a h
  obtain ⟨p,m,r⟩ := List.mem_flatMap.mp h
  rw [x.property.2 _ m] at r; cases r⟩

def out (σ : α → U) (i : α) := atom (initial.symm (fixedFiber (σ i)))

@[simp] theorem read_out (σ : α → U) (i : α) : read (out σ i) = (σ i).val :=
  congrArg Subtype.val (initial.apply_symm_apply _)

theorem ready (w : World) (σ : α → U) (i : α) : Avail w (out σ i) := by intro _ m; cases m

theorem link_out (w : World) (σ : α → U) (l : List α) (k : ℕ) : Link k w l σ (out σ) := by
  classical
  let s := insert first (l.flatMap fun i => (σ i).val.pts).toFinset
  let t : Pairs := s.image fun p => (p,p)
  have e {p : Point} (h : p ∈ s) : p.key.names = [] := by
    rcases Finset.mem_insert.mp h with rfl|j; rfl
    obtain ⟨i,_,m⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp j)
    exact (σ i).property.2 _ m
  refine ⟨t,⟨⟨?_,?_⟩,Finset.mem_image_of_mem (fun p => (p,p)) (Finset.mem_insert_self ..),?_,?_⟩,?_⟩
  · intro a j; obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp j; exact fun _ _ => rfl
  · intro a j b m; obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp j; obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp m; rfl
  · intro a j; obtain ⟨p,r,rfl⟩ := Finset.mem_image.mp j; exact e r
  · intro a j; obtain ⟨p,r,rfl⟩ := Finset.mem_image.mp j; change usable w p.key; simp [usable,e r]
  intro i m
  rw [read_out]
  refine ⟨id,fun p h => ?_,Raw.act_eq fun _ _ => rfl⟩
  exact Finset.mem_image_of_mem (fun p => (p,p)) (Finset.mem_insert_of_mem
    (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨i,m,h⟩)))

theorem negative (src : Source.Base p) (bad : ¬Real σ p)
    (l : Lose o ρ w) (pay : Pay w (bank L (k+1))) (d : size p ≤ L) (b : size p < k) :
    ∃ v f, Step o ρ w v L k f ∧ No body o ρ v (tr (out σ) true p) ∧
      Trace body o ρ L k v (tr (out σ) true p) := by
  let A := tr id true p
  obtain ⟨v,f,t,a⟩ := decideN body l pay (A := A.map (out σ)) (by rw [N.depth_map]; exact d)
  rw [N.map_map,show shift f ∘ out σ = out σ from rfl] at a
  have n : No body o ρ v (A.map (out σ)) := by
    apply a.resolve_left
    intro u
    have h : N.Holds V σ A.dual := by
      rw [N.holds_dual,tr_real (R5KFairRegular.matrix src) _ _ (fun _ _ => False),comp_id]; exact bad
    apply closed (ready v σ) (link_out ..) h t.lose t.paid (by rw [N.depth_dual]; exact d)
      (by rw [N.depth_dual]; exact b)
    rwa [No,N.map_dual,N.dual_dual]
  have r := track A t.lose t.paid d b (ready v σ) n
  simp only [A,tr_map,comp_id] at n r
  exact ⟨v,f,t,n,r⟩

/-- Derive collection in the comparison domain by installing the opposite
label on a single real edge if collection were false there. -/
theorem real_collect (o : OrderD) {p : Formula} (m : Matrix true p) (fr : ¬p.free false 3)
    (u : ℕ → U) : Real u (Schema.collect p) := by
  by_contra bad
  let L := size (Schema.collect p)
  obtain ⟨x,v,l,_,j⟩ := graph.pair (bank L (reserve L + 1))
  let w : World := ⟨v,{x.val},by simpa using (show x.val < v.val from l),{0},0⟩
  let ρ : Valuation := fun _ => Order.succ (Inc o v)
  have loss : Lose o ρ w := fun _ _ => Order.lt_succ _
  have pay : Pay w (bank L (reserve L + 1)) := ⟨_,Finset.mem_singleton_self _,j⟩
  obtain ⟨a,_,t,n,_⟩ := negative (.collect m fr) bad loss pay le_rfl (by unfold reserve L; omega)
  exact collect body_low body_full t.lose (t.paid.lower (by unfold bank reserve; omega)) le_rfl fr
    (ready a u) n

theorem paid_failure (h : Failure σ p) (z : Core body o ρ Q i L w)
    (pay : Pay w (bank L (reserve L+1))) (d : size p ≤ L) :
    ∃ v f, Step o ρ w v L (reserve L) f ∧ Result o ρ Q i L v p (out σ) σ := by
  have src : Source.Base p := by cases h with | sep _ m a _ => exact .separate m a
  obtain ⟨v,f,t,n,r⟩ := negative src h.falseAt z.lose pay d (by unfold reserve; omega)
  exact ⟨v,f,t,z.move t,t.paid,src,d,ready v _,n,r,link_out ..,h⟩
end R5KFairMobilePairs
