import R5KFairMobileTree
set_option autoImplicit false
noncomputable section
namespace R5KFairMobile
open Function R5KFairCompile R5KLogic R5KLowerGap Point
open R5KLowerRestart.FairRun (X)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KLowerRestart.FairRun (graph)

variable {α : Type} {k i L : ℕ} {w : World} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {σ : ℕ → U} {p : Formula}

def out (σ : α → U) (i : α) := atom (index.symm (σ i))

theorem ready (w : World) (σ : α → U) (i : α) : Avail w (out σ i) := by intro _ m; cases m

theorem link_out (w : World) (σ : α → U) (l : List α) (k : ℕ) : Link k w l σ (out σ) := by
  classical
  let ptr : U → Point := Sum.elim (fun _ => first) (fun i => ⟨⟨[]⟩,i⟩)
  let s := insert first (l.map (ptr ∘ σ)).toFinset
  let t : Pairs := s.image fun p => (p,p)
  have e {p : Point} (h : p ∈ s) : p.key.names = [] := by
    rcases Finset.mem_insert.mp h with rfl|j; rfl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp j)
    rw [comp_apply]; cases σ i <;> rfl
  refine ⟨t,⟨⟨?_,?_⟩,Finset.mem_image_of_mem (fun p => (p,p)) (Finset.mem_insert_self ..),?_,?_⟩,?_⟩
  · intro a j; obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp j; exact fun _ _ => rfl
  · intro a j b m; obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp j; obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp m; rfl
  · intro a j; obtain ⟨p,r,rfl⟩ := Finset.mem_image.mp j; exact e r
  · intro a j; obtain ⟨p,r,rfl⟩ := Finset.mem_image.mp j; change usable w p.key; simp [usable,e r]
  intro i m
  have h : ptr (σ i) ∈ s := Finset.mem_insert_of_mem (List.mem_toFinset.mpr
    (List.mem_map_of_mem (f := ptr ∘ σ) m))
  rw [out,atom,decode,Equiv.apply_symm_apply]
  generalize σ i = a at h ⊢; cases a
  · rfl
  exact Finset.mem_image_of_mem (fun p => (p,p)) h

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

def heights (i : ℕ) := blockEnum.symm ⟨_,inBlock i⟩

def exEnv (i : ℕ) : U := extra (heights (if i = 1 then 1 else 0))
abbrev two := Formula.ex 2 Small.pairing.form
abbrev one := Formula.ex 2 (Source.sep (.eq 0 4))

theorem two_bad : Failure exEnv two := .pair (.inl (by simp [Basic,exEnv,extra,base]))

theorem one_bad : Failure exEnv one := by
  have mem : Mem V (exEnv 4) (exEnv 1) := by
    unfold exEnv; rw [extra_lt]; simp [value,heights]
  apply Failure.sep _ (.eq 0 4) (by simp [Formula.free])
  by_contra! e
  unfold Missing at e; push Not at e
  obtain ⟨z,h⟩ := e
  have g : Graph.Double V z (exEnv 4) (exEnv 4) := by
    intro t; rw [h]; simp [Real,Formula.Real]; exact fun j => j.symm ▸ mem
  cases z with
  | inl => exact ((g _).mpr (.inl rfl)).elim
  | inr i => exact extra_not_double i _ _ g

def TwoBad (o : OrderD) (ρ : Valuation) (w : World) (L k : ℕ) :=
    Lose o ρ w ∧ Pay w (bank L k) ∧ ∀ p, p = one ∨ p = two →
      No body o ρ w (tr (out exEnv) true p) ∧ Trace body o ρ L k w (tr (out exEnv) true p)

theorem both_bad (l : Lose o ρ w) (pay : Pay w (bank L (k+2))) (d : size one ≤ L)
    (e : size two ≤ L) (b : L < k) :
    ∃ u v f g, Step o ρ w u L (k+1) f ∧ Step o ρ u v L k g ∧ TwoBad o ρ v L k := by
  obtain ⟨u,f,t,n,_⟩ := negative (.separate (.eq 0 4) (by simp [Formula.free])) one_bad.falseAt l pay d
    (d.trans_lt (by omega))
  obtain ⟨v,g,r,s,h⟩ := negative .pair two_bad.falseAt t.lose t.paid e (e.trans_lt b)
  refine ⟨_,_,_,_,t,r,r.lose,r.paid,?_⟩
  intro p m; rcases m with rfl|rfl
  · have j : No body o ρ v (tr (out exEnv) true one) := carry n r d
    refine ⟨j,?_⟩
    have eq : (tr id true one).map (out exEnv) = tr (out exEnv) true one := by rw [tr_map,comp_id]
    rw [← eq] at j ⊢; exact track _ r.lose r.paid d (d.trans_lt b) (ready v exEnv) j
  exact ⟨s,h⟩

theorem concrete (o : OrderD) (L : ℕ) (d : size one ≤ L) (e : size two ≤ L) :
    ∃ ρ w, TwoBad o ρ w L (reserve L) ∧
      ∀ p, size (Schema.collect p) ≤ L → ¬p.free false 3 →
        ∀ τ, (∀ j, Avail w (τ j)) → ¬No body o ρ w (tr τ true (Schema.collect p)) := by
  obtain ⟨x,v,l,_,j⟩ := graph.pair (bank L (reserve L + 2))
  let w : World := ⟨v,{x.val},by simpa using (show x.val < v.val from l),{0},0⟩
  let ρ : Valuation := fun _ => Order.succ (Inc o v)
  have loss : Lose o ρ w := fun _ _ => Order.lt_succ _
  have pay : Pay w (bank L (reserve L + 2)) := ⟨_,Finset.mem_singleton_self _,j⟩
  obtain ⟨_,_,_,_,_,_,h⟩ := both_bad loss pay d e (by unfold reserve; omega)
  exact ⟨_,_,h,fun _ sm fr _ a => collect body_low body_full h.1
    (h.2.1.lower (by unfold bank reserve; omega)) sm fr a⟩
end R5KFairMobile
