import R5KFairRepairPrices
import R5KRootReviewCut
set_option autoImplicit false
noncomputable section
namespace R5KFairRepair
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobilePairs R5KFairCutTrace
open R5KFairMobile (Point Pairs om)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairAudit R5KFairSimultaneous
open R5KFairSelect (Actual)
open R5KFairOrdinal (Used)
open R5KRootReview (Route)
variable {F : Set Formula} {o : OrderD} {Q : Declared.Order} {ρ : Valuation}
  {v w : World} {i L m : ℕ} {d : Tree F false true [goal Q]}
  {p : Formula} {s : Site} {η : ℕ → U}
  {α X : Type} {a c : α} {Γ : List (N α)} {R : Relation X} {σ : α → X} {τ : ℕ → X}

theorem refute {e : Tree F a c Γ} (h : R5KRootReview.Miss R σ Γ) (t : Route R p τ e σ) :
    ¬R5KRootReview.Real R τ p := by
  induction e with
  | ident | refl | subst | good | test => simp [Route] at t
  | source _ _ src _ =>
    rw [Route] at t
    obtain ⟨rfl,θ,rfl,rfl⟩ := t
    exact fun r => h _ List.mem_cons_self ((tr_real (R5KFairRegular.matrix src) _ _ _).mpr r)
  | weak sub _ ih => exact ih (fun _ m => h _ (sub m)) t
  | both _ _ ih jh =>
    rw [Route] at t
    rcases t with ⟨k,t⟩|⟨k,t⟩
    · exact ih (h.tail.cons k) t
    exact jh (h.tail.cons k) t
  | cut _ _ _ ih jh =>
    rw [Route] at t
    rcases t with ⟨k,t⟩|⟨k,t⟩
    · exact ih (h.cons k) t
    exact jh (h.cons (by rw [N.holds_dual]; exact not_not.mpr k)) t
  | left _ ih => exact ih (h.tail.cons (fun r => h _ List.mem_cons_self (.inl r))) t
  | right _ ih => exact ih (h.tail.cons (fun r => h _ List.mem_cons_self (.inr r))) t
  | ex x _ ih =>
    apply ih (h.tail.cons ?_) t
    rw [N.holds_inst]; exact fun k => h _ List.mem_cons_self ⟨σ x,k⟩
  | all _ ih =>
    rw [Route] at t
    obtain ⟨y,k,r⟩ := t
    apply ih (R5KRootReview.Miss.cons _ k) r
    intro A m
    obtain ⟨D,b,rfl⟩ := List.mem_map.mp m
    rw [N.holds_map]; exact h.tail _ b

theorem site_used {e : Tree F a c Γ} {r : List Bool} (j : s ∈ sites e r) : Used s.2 e := by
  induction e generalizing r <;> simp only [sites,Finset.mem_singleton,Finset.mem_union] at j
  all_goals first | exact False.elim (Finset.notMem_empty _ j) | rw [Used]; grind

theorem not_collect {q : Formula} (mat : Matrix true q) (fr : ¬q.free false 3)
    {δ : ℕ → Obj} (z : Visit body o ρ Q i L d R5KFairCompile.initial w)
    (h : History body o ρ Q i L v s δ d [] R5KFairCompile.initial w) : s.2 ≠ Schema.collect q := by
  obtain ⟨ξ,b,_⟩ := recover_root z h le_rfl
  have k := b.data.2.2.2
  intro e; rw [e] at k; exact k (real_collect o mat fr ξ)

open R5KRootReview.Cut in
theorem not_sep (mat : Matrix true p) (fr : ¬p.free false 2) (τ : ℕ → R5KRootReview.Cut.U) :
    ¬Route W (sep p) τ d (R5KRootReview.start small large) := by
  intro r
  apply refute _ r (formed.sep mat fr τ)
  intro A m; obtain rfl := List.mem_singleton.mp m; exact no_goal Q _

/-- Indispensability concerns all proofs over the given stock. -/
def Necessary (Q : Declared.Order) (F : Set Formula) (p : Formula) := p ∈ F ∧
  ¬Prov (F \ {p}) false true [goal Q] ∧ ∀ e : Tree F false true [goal Q], Used p e

theorem needs (e : Essential Q F) (j : p ∈ F) : Necessary Q F p := by
  refine ⟨j,e.indispensable j,fun t => ?_⟩
  obtain ⟨_,k⟩ := e.occurs t j
  exact site_used k

structure Pinned (d : Tree F false true [goal Q]) (s : Site) (η : ℕ → U) (p : Formula) (x : U) : Prop where
  choice : Selected d s η
  eq : s.2 = sep p
  mat : Matrix true p
  fresh : ¬p.free false 2
  necessary : Necessary Q F (sep p)
  hard : OldHard (picked η p) ∨ (¬OldHard (picked η p) ∧ LayerHard η p)
  hole : Guard η p x
  bounded : Tiny d.cuts x ∧ ∀ z y, y ∈ errors η p z → Tiny d.cuts y
  actual : ∀ {o ρ i L m v}, Scene o ρ Q i L m v → d.height+1 < m → d.cuts < m →
    Actual body o ρ Q d i L v s (out η)
  other : ∀ τ, ¬Route R5KRootReview.Cut.W (sep p) τ d
    (R5KRootReview.start R5KRootReview.Cut.small R5KRootReview.Cut.large)

theorem pinned (o : OrderD) (e : Essential Q F) (d : Tree F false true [goal Q]) :
    ∃ s η p x, Pinned d s η p x := by
  obtain ⟨s,η,a⟩ := selected d
  obtain ⟨p,j,t,f,_,g⟩ := a.path.path.obstruction o
  obtain ⟨x,h⟩ := guard_iff.mp (missing_iff.mpr g)
  have m := a.path.path.data.2.1
  rw [j] at m
  exact ⟨s,η,p,x,a,j,t,f,needs e m,hard_iff.mp (missing_iff.mpr g),h,
    ⟨(a.tiny 1).mem h.1,fun _ _ k => (a.tiny 1).mem k.1⟩,
    fun b ht cut => (a.run b ht cut).1,not_sep t f⟩

open R5KRootReview.Cut (W small large Hard)

theorem distinct_routes (o : OrderD) (e : Essential Q F) (d : Tree F false true [goal Q]) :
    ∃ s η p x q, Pinned d s η p x ∧ Necessary Q F (Schema.collect q) ∧
      Matrix true q ∧ ¬q.free false 3 ∧ sep p ≠ Schema.collect q ∧
      (∃ τ, Route W (Schema.collect q) τ d (R5KRootReview.start small large) ∧
        R5KRootReview.Gap W τ q ∧ ∀ z, (Hard τ q z).Infinite) ∧
      ∀ (t : Tree F false true [goal Q]) {o' ρ i L w v s' δ},
        Visit body o' ρ Q i L t R5KFairCompile.initial w →
        History body o' ρ Q i L v s' δ t [] R5KFairCompile.initial w → s'.2 ≠ Schema.collect q := by
  obtain ⟨s,η,p,x,k⟩ := pinned o e d
  obtain ⟨q,j,_,mat,fr,τ,r,a⟩ := R5KRootReview.Cut.actual d
  refine ⟨s,η,p,x,q,k,needs e j,mat,fr,?_,⟨τ,r,a⟩,fun _ {_ _ _ _ _ _ _ _} z h => not_collect mat fr z h⟩
  intro eq
  apply k.other τ
  rwa [eq]

theorem fixed_iff (d : Tree F false true [goal Q]) :
    Repair o Q F ↔ ∃ m L, d.height+1 < m ∧ d.cuts < m ∧ R5KFairCompile.width Q m ≤ L ∧
      ¬Encounter o d m L := by
  constructor
  · intro r
    have h := repair_iff.mp r
    unfold R5KFairSpan.Persistent at h; push Not at h
    obtain ⟨n,a⟩ := h
    let k := max d.budget n
    have ht := d.bounds.2.1.trans_le (le_max_left d.budget n)
    have cut := d.bounds.2.2.trans_le (le_max_left d.budget n)
    refine ⟨k,R5KFairCompile.width Q k,ht,cut,le_rfl,?_⟩
    rintro ⟨ρ,i,v,_,_,j,_⟩
    exact a i ((charge j).lower (by unfold R5KFairEscape.reserve bank fuel k; omega))
  rintro ⟨m,L,ht,cut,b,no⟩
  exact repair_empty.mpr ⟨m,L,b,mt (encounter_iff ht cut).mpr no⟩
end R5KFairRepair
