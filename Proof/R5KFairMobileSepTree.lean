import R5KFairMobileSepGuard
set_option autoImplicit false
noncomputable section
namespace R5KFairMobileSep
open Function R5KFairCompile R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded

open R5KFairMobile
open R5KFairOrdinal (Slim dec)

variable {σ : ℕ → U} {p : Formula} {τ : ℕ → Obj} {k L i m : ℕ} {w : World}
  {o : OrderD} {ρ : Valuation} {Q : Declared.Order} {F : Set Formula}

abbrev cut (p : Formula) := Formula.ex 2 (Source.sep p)
def Lower (x : Obj) := ∃ i, decode x = .inl i

theorem basic_iff {l : List ℕ} (h : Link k w l σ τ) {j : ℕ} (a : j ∈ l) :
    Basic (σ j) ↔ Lower (τ j) := by
  obtain ⟨_,_,t⟩ := h
  have d := t j a
  unfold Lower R5KFairMobile.Basic
  generalize σ j = y at d ⊢; generalize decode (τ j) = x at d ⊢
  cases y <;> cases x <;> simp [Aligns,R5KFairMobile.base] at d ⊢

theorem domain_mem (p : Formula) : 1 ∈ (tr id true (cut p)).params := by
  apply (R5KLogic.support ..).mpr
  refine ⟨1,?_,rfl⟩
  simp [Source.sep,every,bounded,Formula.free,Formula.imp,bel]

theorem free_mem {j : ℕ} (f : p.free false j) (u : j ≠ 0) (v : j ≠ 2) :
    j ∈ (tr id true (cut p)).params := by
  apply (R5KLogic.support ..).mpr
  refine ⟨j,?_,rfl⟩
  exact ⟨fun _ => v,.inl ⟨fun _ => u,.inr (.inr f)⟩⟩

def Residue (τ : ℕ → Obj) (σ : ℕ → U) (p : Formula) :=
  (¬Lower (τ 1) ∧ Hole (selected σ p)) ∨
  ((sectionB (selected σ p)).Infinite ∧ ((¬Lower (τ 1) ∧ Wide (selected σ p)) ∨
    (Complex (selected σ p) ∧ ∃ j, j ≠ 0 ∧ j ≠ 2 ∧ GuardOf j p ∧ ¬Lower (τ j))))

theorem residue_iff (mat : Matrix true p) (fr : ¬p.free false 2)
    (j : Link k w (tr id true (cut p)).params σ τ) : Missing σ p ↔ Residue τ σ p := by
  constructor
  · intro d
    rcases necessary mat fr d with ⟨b,h|h⟩|⟨h,l,u,v,e,a⟩
    · exact .inl ⟨mt (basic_iff j (domain_mem p)).mpr b,h⟩
    · exact .inr ⟨infinite_base d h.1,.inl ⟨mt (basic_iff j (domain_mem p)).mpr b,h⟩⟩
    exact .inr ⟨infinite_base d h.1,.inr ⟨h,l,u,v,e,mt (basic_iff j (free_mem e.free u v)).mpr a⟩⟩
  intro h; apply exact_split.mpr
  rcases h with ⟨_,e⟩|⟨_,⟨_,e⟩|⟨e,_⟩⟩
  · exact .inl e
  · exact .inr (.inl e)
  exact .inr (.inr e)

theorem actual_residue (mat : Matrix true p) (fr : ¬p.free false 2)
    (l : Lose o ρ w) (pay : Pay w (bank L k)) (a : ∀ j, Avail w (τ j))
    (d : size (cut p) ≤ L) (b : size (cut p) < k)
    (n : No body o ρ w (tr τ true (cut p))) (j : Link k w (tr id true (cut p)).params σ τ) :
    Residue τ σ p := by
  apply (residue_iff mat fr j).mp; apply (sep_iff fr).mp; intro t
  have e : N.Holds V σ (tr id true (cut p)) := by
    rw [tr_real (R5KFairRegular.matrix (.separate mat fr)) _ _ (fun _ _ => False),comp_id]; exact t
  apply closed a j e l pay d b; rwa [tr_map,comp_id]

theorem safe_closed (mat : Matrix true p) (fr : ¬p.free false 2)
    (l : Lose o ρ w) (pay : Pay w (bank L k)) (a : ∀ j, Avail w (τ j))
    (d : size (cut p) ≤ L) (b : size (cut p) < k)
    (dom : Lower (τ 1)) (safe : ∀ j, 3 ≤ j → GuardOf j p → Lower (τ j)) :
    ¬No body o ρ w (tr τ true (cut p)) := by
  intro n; obtain ⟨_,j⟩ := link w _ τ a k
  rcases actual_residue mat fr l pay a d b n j with ⟨h,_⟩|⟨_,⟨h,_⟩|⟨_,i,r,t,u,h⟩⟩
  · exact h dom
  · exact h dom
  by_cases e : i = 1
  · subst i; exact h dom
  exact h (safe _ (by omega) u)

theorem local_decision (mat : Matrix true p) (fr : ¬p.free false 2)
    (l : Lose o ρ w) (pay : Pay w (bank L (k+1))) (a : ∀ j, Avail w (τ j))
    (d : size (cut p) ≤ L) (b : size (cut p) < k) :
    ∃ v f, Step o ρ w v L k f ∧ ∀ σ, Link k w (tr id true (cut p)).params σ τ →
      (Residue τ σ p ↔ No body o ρ v (tr (shift f ∘ τ) true (cut p)) ∧
        Trace body o ρ L k v (tr (shift f ∘ τ) true (cut p))) ∧
      (¬Residue τ σ p ↔ Yes body o ρ v (tr (shift f ∘ τ) true (cut p))) := by
  let D := tr id true (cut p)
  obtain ⟨v,f,t,y⟩ := decideN body l pay (A := D.map τ) (by rw [N.depth_map]; exact d)
  rw [N.map_map] at y
  refine ⟨v,f,t,fun σ j => ?_⟩
  have av (i) := available t.toKeep (a i)
  have bad (e : Residue τ σ p) : ¬Yes body o ρ v (D.map (shift f ∘ τ)) := by
    intro u
    have h : N.Holds V σ D.dual := by
      rw [N.holds_dual,tr_real (R5KFairRegular.matrix (.separate mat fr)) _ _ (fun _ _ => False),comp_id]
      exact (sep_iff fr).mpr ((residue_iff mat fr j).mpr e)
    apply closed (A := D.dual) av (by rw [N.params_dual]; exact j.move t.toKeep) h t.lose t.paid
      (by rw [N.depth_dual]; exact d) (by rw [N.depth_dual]; exact b)
    rwa [No,N.map_dual,N.dual_dual]
  have neg (n : No body o ρ v (D.map (shift f ∘ τ))) : Residue τ σ p := by
    simp only [D,tr_map,comp_id] at n
    apply (residue_iff mat fr j).mp
    apply (residue_iff mat fr (j.move t.toKeep)).mpr
    exact actual_residue mat fr t.lose t.paid av d b n (j.move t.toKeep)
  have eq : D.map (shift f ∘ τ) = tr (shift f ∘ τ) true (cut p) := by simp only [D,tr_map,comp_id]
  rw [← eq]
  refine ⟨⟨fun e => ?_,fun z => neg z.1⟩,fun h => y.resolve_right (mt neg h),fun u e => bad e u⟩
  have n := y.resolve_left (bad e)
  exact ⟨n,track D t.lose t.paid d b av n⟩

def Sharpen (τ : ℕ → Obj) (σ : ℕ → U) (p : Formula) :=
  p = .ex 2 Small.pairing.form ∨
    ∃ q, p = cut q ∧ Matrix true q ∧ ¬q.free false 2 ∧ Residue τ σ q

theorem sharpen (h : Result o ρ Q i L w p τ σ) : Sharpen τ σ p := by
  have u := h.badSource
  cases u with
  | pair => exact .inl rfl
  | sep q a b d => exact .inr ⟨q,rfl,a,b,(residue_iff a b h.matched).mp d⟩

theorem tree (d : Tree F false true [goal Q]) (ht : d.height+1 < m) (cuts : d.cuts < m)
    (z : Core body o ρ Q i L w) (budget : width Q m ≤ L)
    (pay : Pay w (bank L (reserve L+m+1))) :
    ∃ q ∈ F, occurs d q ∧ ∃ v τ σ, Result o ρ Q i L v q τ σ ∧ Sharpen τ σ q := by
  obtain ⟨q,a,u,v,τ,σ,h⟩ := runTree d ht cuts z budget pay
  exact ⟨q,a,u,v,τ,σ,h,sharpen h⟩
end R5KFairMobileSep
