import R5KFairMobileUnionCommon
set_option autoImplicit false
noncomputable section
namespace R5KFairMobileUnion
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobile
open R5KLowerRestart.FairRun (X graph)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairAudit R5KFairSimultaneous R5KFairSelect
open R5KWorlds (rank)
variable {α : Type} {w v u : World} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {i L m k n q : ℕ} {f g : X → X} {x : X} {A : N α} {σ : α → U} {τ : α → Obj}
  {a c : α} {F : Set Formula} {Γ : List (N α)} {s : Site} {r : List Bool}
variable {η : ℕ → U} {d : Tree F false true [goal Q]}
open R5KFairEscape (reserve)

structure Floor (o : OrderD) (ρ : Valuation) (q : ℕ) (v : World) : Prop where
  lose : Lose o ρ v
  paid : Pay v q
  least : ∀ u f, Pass o ρ v u q f → v.d ≤ u.d

theorem minimize_pass (loss : Lose o ρ w) (paid : Pay w q) :
    ∃ v f, Pass o ρ w v q f ∧ Floor o ρ q v := by
  letI := o
  let S : Set D := {x | ∃ v f, Pass o ρ w v q f ∧ v.d = x}
  obtain ⟨_,⟨v,f,p,rfl⟩,low⟩ := (IsWellFounded.wf (α := D) (r := (· < ·))).has_min S
    ⟨w.d,w,id,same loss paid,rfl⟩
  exact ⟨v,f,p,p.lose,p.paid,fun u g h => le_of_not_gt (low u.d ⟨u,_,join p h,rfl⟩)⟩

/-- The terminal control cannot be improved, even by registering a new name. -/
theorem Floor.thin (a : Floor o ρ q v) (x : X) (h : x < v.d.val) (e : Edge q x v.d.val) :
    ¬ Edge (q+1) x v.d.val ∧ ∀ y < x, ¬Edge q y x := by
  let w : World := ⟨v.d,insert x v.S,by
    intro y j; rcases Finset.mem_insert.mp j with rfl|j; exact h; exact v.below _ j,v.A,v.L⟩
  have add : Keep v w q id := ⟨⟨fun t => Finset.mem_insert_of_mem t.1,fun _ _ t => t,
    fun _ => le_rfl,Finset.Subset.refl _,le_rfl,fun _ _ _ t => t⟩,fun _ _ _ t => t⟩
  have m : x ∈ w.S := Finset.mem_insert_self ..
  constructor
  · intro ed
    have p : Pay w (q+1) := ⟨x,m,ed⟩
    obtain ⟨u,f,_,j⟩ := fresh p (Nat.lt_succ_self q)
    exact j.lt.not_ge (a.least u _ ⟨chain add j.toKeep (Nat.le_succ _),
      a.lose.down j.lt.le j.same,j.paid⟩)
  intro y l t
  obtain ⟨u,f,k,r,eq,b,_⟩ := reflect m e q
  let z : World := ⟨u.d,insert y u.S,by
    intro c j; rcases Finset.mem_insert.mp j with rfl|j; exact l.trans_eq eq.symm; exact u.below _ j,u.A,u.L⟩
  have ins : Keep u z q id := ⟨⟨fun t => Finset.mem_insert_of_mem t.1,fun _ _ t => t,
    fun _ => le_rfl,Finset.Subset.refl _,le_rfl,fun _ _ _ t => t⟩,fun _ _ _ t => t⟩
  exact r.lt.not_ge (a.least z _ ⟨chain (chain add k le_rfl) ins le_rfl,a.lose.down r.lt.le b,
    y,Finset.mem_insert_self ..,by change Edge q y u.d.val; rwa [eq]⟩)

theorem Floor.exact (a : Floor o ρ q v) (n : ℕ) : Pay v n ↔ n ≤ q := by
  refine ⟨?_,a.paid.lower⟩
  rintro ⟨x,j,e⟩
  by_contra! l
  exact (a.thin x (v.below _ j) (lower e l.le)).1 (lower e l)

/-- A redundant stack entry is kept during the installation. This permits
absorption of the minimizing pass into the original second step. -/
theorem floor_edge (bud : R5KFairCompile.width Q m ≤ L) {p t : D} (l : p < t)
    (e : Edge (bank L (fuel L m + 9)) p.val t.val) :
    Inc o t < rank Q i ↔ ∃ v, Started o Q i L (fuel L m) (single i p t l) v ∧
      Same o (rank Q) Q i L m v ∧ Floor o (rank Q) (reserve L m) v := by
  constructor
  · intro hi
    obtain ⟨w,⟨loss,fee,a,f,g,t₁,t₂,z⟩,cash⟩ := funded 1 (by unfold R5KFairCompile.width at bud; omega) l e hi
    rw [Funds,List.replicate_succ] at cash
    obtain ⟨x,j,_,ed,tail⟩ := cash
    obtain ⟨u,k,_,r,h,_⟩ := freshAt j.1 ed (show bank L (fuel L m+7) < reserve L m by unfold R5KFairEscape.reserve bank; omega)
    have left : Funds u (reserve L m) 0 := Stack.future tail h
    obtain ⟨v,b,s,low⟩ := minimize_pass (t₂.lose.down r.lt.le r.same) left.pay
    have step : Step o (rank Q) w v L (fuel L m+7) (b ∘ k) :=
      ⟨chain r.toKeep s.toKeep le_rfl,s.lose,s.paid.lower (by unfold R5KFairEscape.reserve bank; omega)⟩
    have core (C : Body) := (z C).2.move step
    have diag : Diagram o (rank Q) L u := install r (by unfold bank fuel; omega)
    exact ⟨v,⟨loss,fee,a,f,(b ∘ k) ∘ g,t₁,⟨chain t₂.toKeep step.toKeep le_rfl,s.lose,step.paid⟩,
      fun C => ⟨(z C).1,core C⟩⟩,⟨⟨s.paid.lower (by unfold R5KFairEscape.reserve bank; omega),core⟩,
      diag.move s.toKeep (by unfold R5KFairEscape.reserve bank; omega),bud⟩,low⟩
  rintro ⟨_,a,_⟩; exact a.1 i (Finset.mem_singleton_self _)
end R5KFairMobileUnion
