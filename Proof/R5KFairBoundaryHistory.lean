import R5KFairBoundaryKeys

/-! One branch and assignment remain usable for any finite enlargement of
the number list inside the flat tail. No equality of the two games is used. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairBoundary
open R5KLowerGap R5KWorlds R5KFairCompile R5KFairAudit R5KFairSelect R5KFairEscape
open R5KFairSimultaneous R5KLogic OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic
open R5KLowerRestart.FairRun (X)
open Function
variable {F : Set Formula} {o : OrderD} {Q : Declared.Order} {ρ : Valuation}
  {B : Body} {w v : World} {i j L m : ℕ} {s : Site} {τ : ℕ → Obj}
  {α : Type} {a c : α} {Γ : List (N α)} {σ : α → Obj} {r : List Bool}
  {d : Tree F false true [goal Q]}

theorem remark (z : Core B o ρ Q i L w) (h : j ∈ w.A) : Core B o ρ Q j L w := by
  obtain ⟨x,g,y,k,_⟩ := holds.mp z.num
  exact ⟨z.lose,z.len,holds.mpr ⟨x,g,y,k,fun _ _ u _ => u.nums h⟩,z.bad⟩

theorem visit {t : Tree F a c Γ} (z : Visit B o ρ Q i L t σ w) (h : j ∈ w.A) :
    Visit B o ρ Q j L t σ w :=
  ⟨⟨remark z.1.toCore h,z.1.ready,z.1.small,z.1.large,z.1.cap,z.1.no⟩,z.2⟩

theorem history (t : Tree F a c Γ) (p : History B o ρ Q i L v s τ t r σ w) (h : j ∈ w.A) :
    History B o ρ Q j L v s τ t r σ w := by
  induction t generalizing r w with
  | ident | refl | subst | good | test => simp [History] at p
  | source => rw [History] at p ⊢; exact p
  | weak _ _ ih => rw [History] at p ⊢; exact ⟨visit p.1 h,ih p.2 h⟩
  | both _ _ ih jh | cut _ _ _ ih jh =>
    rw [History] at p ⊢
    obtain ⟨u,f,z,y|y⟩ := p
    · exact ⟨u,f,z,.inl ⟨visit y.1 (z.nums h),ih y.2 (z.nums h)⟩⟩
    exact ⟨u,f,z,.inr ⟨visit y.1 (z.nums h),jh y.2 (z.nums h)⟩⟩
  | left _ ih | right _ ih | ex _ _ ih =>
    rw [History] at p ⊢
    obtain ⟨u,f,z,y,k⟩ := p
    exact ⟨u,f,z,visit y (z.nums h),ih k (z.nums h)⟩
  | all _ ih =>
    rw [History] at p ⊢
    obtain ⟨u,f,x,z,g,y,k⟩ := p
    exact ⟨u,f,x,z,g,visit y (z.nums h),ih k (z.nums h)⟩

def Tail (Q : Declared.Order) (i : ℕ) (S : Finset ℕ) := ∀ j ∈ S, rank Q i ≤ rank Q j

def Shared (B : Body) (o : OrderD) (ρ : Valuation) (Q : Declared.Order)
    (d : Tree F false true [goal Q]) (i L : ℕ) (w : World) (s : Site) (τ : ℕ → Obj) :=
  Actual B o ρ Q d i L w s τ ∧ ∀ S : Finset ℕ, Tail Q i S →
    ∀ j ∈ S, Actual B o ρ Q d j L (Fold.extend w S) s τ

theorem share (h : Actual B o ρ Q d i L w s τ) (flat : Fold.Flat Q i ρ)
    (fit : d.height+1 < m ∧ d.cuts < m) (budget : width Q m ≤ L)
    (pay : Pay w (bank L (fuel L m))) : Shared B o ρ Q d i L w s τ := by
  refine ⟨h,?_⟩
  intro S sub j mem
  let u := Fold.extend w S
  have post : Keep w u (bank L 1) id :=
    ⟨⟨fun r => r.1,fun _ _ l => l,fun _ => le_rfl,Finset.subset_union_left,le_rfl,
      fun _ _ _ g => g⟩,fun _ _ _ g => g⟩
  have t := switch emptyB h.obs.1
  have loss : Lose o ρ u := (Fold.install ⟨t.lose,le_rfl,t.num,t.bad⟩ flat S sub).lose
  have cash : Pay u (bank L (fuel L m)) := pay
  have a : j ∈ u.A := Finset.mem_union_right _ mem
  unfold width at budget
  have cap : Cap L [goal Q] := by intro A r; obtain rfl := List.mem_singleton.mp r; omega
  obtain ⟨sz,f,_,b,p⟩ := advance d h.root h.path cap (by omega) (by omega)
    (cash.lower (by unfold bank fuel; omega)) loss le_rfl (by unfold bank; omega) post
  rw [fixed_initial] at b p
  rw [shift_id,id_comp] at p
  have ready : R5KFairAxioms.Ready u τ := h.data.ready
  have neg := H.carry h.obs.2.2.2.1 post (cheap (by
    rw [depth,N.depth_dual,← show (tr id true s.2).map τ = tr τ true s.2 from by rw [tr_map,comp_id],N.depth_map]
    exact sz) 1)
  rw [move_id] at neg
  have fee : Pay u (bank L (L+1)) := cash.lower (by unfold bank fuel; omega)
  have e : (tr id true s.2).map τ = tr τ true s.2 := by rw [tr_map,comp_id]
  have trc := track (B:=B) (tr id true s.2) loss fee sz (Nat.lt_succ_of_le sz) ready (by rwa [e])
  rw [e] at trc
  exact ⟨h.mem,⟨h.data.mem,h.data.base,sz,ready,rfl⟩,
    ⟨remark b.1.toCore a,fee,.source _ h.data.mem h.data.base _ ready,neg,trc⟩,
    visit b a,history d p a⟩

#print axioms share
end R5KFairBoundary
