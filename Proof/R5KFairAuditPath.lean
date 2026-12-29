import R5KFairAuditTrace

/-! A path records the chosen subtree, the actual substitutions and all
intermediate states. Uniform reserve L+1 is independent of unused axioms. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairAudit
open R5KLowerGap R5KFairCompile R5KLogic R5KWorlds
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic
variable {F : Set Formula} {α : Type} {a c : α} {Γ : List (N α)} {σ : α → Obj}
  {B : Body} {o : OrderD} {ρ : Valuation} {Q : Declared.Order} {w : World} {i L : ℕ}

def Observed (B : Body) (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (F : Set Formula)
    (i L : ℕ) (w : World) (A : N Obj) := Core B o ρ Q i L w ∧ Pay w (bank L (L+1)) ∧
    Origin Q F w A ∧ No B o ρ w A ∧ Trace B o ρ L (L+1) w A

def Visit (B : Body) (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (i L : ℕ)
    (d : Tree F a c Γ) (σ : α → Obj) (w : World) :=
    State B o ρ Q i L w σ a c Γ ∧ Pay w (bank L (L+1+d.height+1))

noncomputable def Walk (B : Body) (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (i L : ℕ)
    (u : World) (A : N Obj) : {α : Type} → {a c : α} → {Γ : List (N α)} →
    Tree F a c Γ → (α → Obj) → World → Prop
  | _,_,_,_, @Tree.source _ _ _ _ T p _ _ _, σ,w => w = u ∧ ∃ τ, T = tr τ true p ∧ A = tr (σ ∘ τ) true p
  | _,a,c,_, .good, σ,w => w = u ∧ A = tr (seed (σ a) (σ c)) true Small.good.form
  | _,a,c,_, .test t, σ,w => w = u ∧ A = tr (Function.update (seed (σ a) (σ c)) 2 (σ t))
      false Small.surjection.form
  | _,_,_,_, .weak _ d, σ,w => Visit B o ρ Q i L d σ w ∧ Walk B o ρ Q i L u A d σ w
  | _,_,_,_, .both d e, σ,w | _,_,_,_, .cut _ d e, σ,w =>
      ∃ v f, Step o ρ w v L (L+1+max d.height e.height+1) f ∧
        ((Visit B o ρ Q i L d (shift f ∘ σ) v ∧ Walk B o ρ Q i L u A d (shift f ∘ σ) v) ∨
         (Visit B o ρ Q i L e (shift f ∘ σ) v ∧ Walk B o ρ Q i L u A e (shift f ∘ σ) v))
  | _,_,_,_, .left d, σ,w | _,_,_,_, .right d, σ,w | _,_,_,_, .ex _ d, σ,w =>
      ∃ v f, Step o ρ w v L (L+1+d.height+1) f ∧
        Visit B o ρ Q i L d (shift f ∘ σ) v ∧ Walk B o ρ Q i L u A d (shift f ∘ σ) v
  | _,_,_,_, .all d, σ,w => ∃ v f x, Step o ρ w v L (L+1+d.height+1) f ∧ Avail v x ∧
        Visit B o ρ Q i L d (extend (shift f ∘ σ) x) v ∧
        Walk B o ρ Q i L u A d (extend (shift f ∘ σ) x) v
  | _,_,_,_, _,_,_ => False

theorem followTree (d : Tree F a c Γ) (cut : d.cuts ≤ L)
    (z : State B o ρ Q i L w σ a c Γ) (paid : Pay w (bank L (L+1+d.height+1))) :
    ∃ u A, Observed B o ρ Q F i L u A ∧ Visit B o ρ Q i L d σ w ∧
      Walk B o ρ Q i L u A d σ w := by
  induction d generalizing w with
  | ident A =>
    have x := z.no _ List.mem_cons_self
    have y := z.no _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [N.map_dual] at y
    exact (conflict z.lose x y).elim
  | refl a => exact (noRefl z.lose paid (x := σ a) (B := B) (z.no _ List.mem_cons_self)).elim
  | @subst α _ _ x y a b d e s r left right =>
    have eq := equality (B := B) z.lose (z.ready x) (z.ready y) (z.no _ List.mem_cons_self)
    have same {a b : α} (h : Change x y a b) : σ a = σ b := by
      rcases h with rfl|⟨rfl,rfl⟩; rfl; exact eq
    have l := z.no _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have t := z.no _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [N.map,No,N.dual,Bool.not_not,same left,same right] at l t
    exact (conflict z.lose l t).elim
  | source p mem base inst =>
    obtain ⟨τ,rfl⟩ := inst
    have cap := z.cap _ List.mem_cons_self
    have n := z.no _ List.mem_cons_self
    have pay : Pay w (bank L (L+1)) := paid.lower (by unfold bank; omega)
    have trc := track _ z.lose pay cap (Nat.lt_succ_of_le cap) z.ready n
    rw [tr_map] at n trc
    refine ⟨w,_,⟨z.toCore,pay,.source p mem base _ (fun j => z.ready (τ j)),n,trc⟩,⟨z,paid⟩,?_⟩
    rw [Walk]; exact ⟨rfl,τ,rfl,rfl⟩
  | good =>
    have cap := z.cap _ List.mem_cons_self
    have n := z.no _ List.mem_cons_self
    have pay : Pay w (bank L (L+1)) := paid.lower (by unfold bank; omega)
    have trc := track _ z.lose pay cap (Nat.lt_succ_of_le cap) z.ready n
    rw [tr_map,seed_map,z.small,z.large] at n trc
    refine ⟨w,_,⟨z.toCore,pay,.good,n,trc⟩,⟨z,paid⟩,?_⟩
    rw [Walk,z.small,z.large]; exact ⟨rfl,rfl⟩
  | test t =>
    have cap := z.cap _ List.mem_cons_self
    have n := z.no _ List.mem_cons_self
    have pay : Pay w (bank L (L+1)) := paid.lower (by unfold bank; omega)
    have trc := track _ z.lose pay cap (Nat.lt_succ_of_le cap) z.ready n
    rw [tr_map,Function.comp_update,seed_map,z.small,z.large] at n trc
    refine ⟨w,_,⟨z.toCore,pay,.test _ (z.ready t),n,trc⟩,⟨z,paid⟩,?_⟩
    rw [Walk,z.small,z.large]; exact ⟨rfl,rfl⟩
  | weak sub _ ih =>
    have p0 := paid
    rw [Tree.height] at paid
    obtain ⟨u,A,t,rest⟩ := ih cut (z.sub sub) (paid.lower (by unfold bank; omega))
    refine ⟨u,A,t,⟨z,p0⟩,?_⟩
    rw [Walk]; exact rest
  | both _ _ ih jh =>
    have p0 := paid
    rw [Tree.height] at paid
    rw [Tree.cuts] at cut
    have d := z.cap _ List.mem_cons_self
    have t := z.no _ List.mem_cons_self
    rw [N.map] at t
    obtain ⟨_,_,s,e|e⟩ := splitAnd z.lose paid t (by simpa only [N.depth,N.depth_map] using d)
    · rw [N.depth] at d
      rw [N.map_map] at e
      obtain ⟨u,A,t,rest⟩ := ih (by omega) ((z.tail.move s).cons (by omega) e) (s.paid.lower (by unfold bank; omega))
      refine ⟨u,A,t,⟨z,p0⟩,?_⟩
      rw [Walk]; exact ⟨_,_,s,.inl rest⟩
    rw [N.depth] at d
    rw [N.map_map] at e
    obtain ⟨u,A,t,rest⟩ := jh (by omega) ((z.tail.move s).cons (by omega) e) (s.paid.lower (by unfold bank; omega))
    refine ⟨u,A,t,⟨z,p0⟩,?_⟩
    rw [Walk]; exact ⟨_,_,s,.inr rest⟩
  | left _ ih =>
    have p0 := paid
    rw [Tree.height] at paid
    have d := z.cap _ List.mem_cons_self
    have t := z.no _ List.mem_cons_self
    rw [N.map] at t
    obtain ⟨_,_,s,e⟩ := useOr z.lose paid t (by simpa only [N.depth,N.depth_map] using d) (.inl rfl)
    rw [N.depth] at d
    rw [N.map_map] at e
    obtain ⟨u,A,t,rest⟩ := ih cut ((z.tail.move s).cons (by omega) e) (s.paid.lower (by unfold bank; omega))
    refine ⟨u,A,t,⟨z,p0⟩,?_⟩
    rw [Walk]; exact ⟨_,_,s,rest⟩
  | right _ ih =>
    have p0 := paid
    rw [Tree.height] at paid
    have d := z.cap _ List.mem_cons_self
    have t := z.no _ List.mem_cons_self
    rw [N.map] at t
    obtain ⟨_,_,s,e⟩ := useOr z.lose paid t (by simpa only [N.depth,N.depth_map] using d) (.inr rfl)
    rw [N.depth] at d
    rw [N.map_map] at e
    obtain ⟨u,A,t,rest⟩ := ih cut ((z.tail.move s).cons (by omega) e) (s.paid.lower (by unfold bank; omega))
    refine ⟨u,A,t,⟨z,p0⟩,?_⟩
    rw [Walk]; exact ⟨_,_,s,rest⟩
  | ex x _ ih =>
    have p0 := paid
    rw [Tree.height] at paid
    have d := z.cap _ List.mem_cons_self
    have t := z.no _ List.mem_cons_self
    rw [N.map] at t
    obtain ⟨_,_,s,e⟩ := useEx z.lose paid t (by simpa only [N.depth,N.depth_map] using d) (z.ready x)
    rw [N.depth] at d
    rw [← map_inst,N.map_map] at e
    obtain ⟨u,A,t,rest⟩ := ih cut ((z.tail.move s).cons (by rw [N.inst,N.depth_map]; omega) e) (s.paid.lower (by unfold bank; omega))
    refine ⟨u,A,t,⟨z,p0⟩,?_⟩
    rw [Walk]; exact ⟨_,_,s,rest⟩
  | all _ ih =>
    have p0 := paid
    rw [Tree.height] at paid
    have d := z.cap _ List.mem_cons_self
    have t := z.no _ List.mem_cons_self
    rw [N.map] at t
    obtain ⟨_,_,s,u,m,e⟩ := splitForall z.lose paid t (by simpa only [N.depth,N.depth_map] using d)
    rw [N.depth] at d
    rw [N.map_map,Option.map_comp_map,← extend_inst] at e
    obtain ⟨u,A,t,rest⟩ := ih cut (((z.tail.move s).eigen u m).cons (by omega) e) (s.paid.lower (by unfold bank; omega))
    refine ⟨u,A,t,⟨z,p0⟩,?_⟩
    rw [Walk]; exact ⟨_,_,_,s,m,rest⟩
  | @cut _ _ _ _ A _ _ ih jh =>
    have p0 := paid
    rw [Tree.height] at paid
    rw [Tree.cuts] at cut
    obtain ⟨_,_,s,e|e⟩ := decideN B z.lose paid (A := A.map σ) (by rw [N.depth_map]; omega)
    · rw [N.map_map] at e
      rw [← N.dual_dual (A.map _)] at e
      rw [← N.map_dual] at e
      obtain ⟨u,A,t,rest⟩ := jh (by omega) ((z.move s).cons (by rw [N.depth_dual]; omega) e) (s.paid.lower (by unfold bank; omega))
      refine ⟨u,A,t,⟨z,p0⟩,?_⟩
      rw [Walk]; exact ⟨_,_,s,.inr rest⟩
    rw [N.map_map] at e
    obtain ⟨u,A,t,rest⟩ := ih (by omega) ((z.move s).cons (by omega) e) (s.paid.lower (by unfold bank; omega))
    refine ⟨u,A,t,⟨z,p0⟩,?_⟩
    rw [Walk]; exact ⟨_,_,s,.inl rest⟩


open OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin OneY.PairPTO OneY.PairPTO.ACA GapStudy.Separation
theorem matrixStep {k : ℕ} (z : Core B o ρ Q i L w) (pay : Pay w (bank L (k+1)))
    (h : Yes B o ρ w ((goal Q).map initial)) (cap : (goal Q).depth ≤ L) :
    ∃ v f, Step o ρ w v L k f ∧ Core B o ρ Q i L v ∧ Pay v (bank L k) ∧ readout B o ρ Q v := by
  obtain ⟨P,eq,small⟩ := goal_form Q
  rw [eq,N.map] at h
  rw [eq,N.depth] at cap
  have no : No B o ρ w (.quant false (P.map (Option.map initial)).dual) := by
    rwa [No,N.dual,N.dual_dual]
  obtain ⟨v,f,r,u,a,t⟩ := splitForall z.lose pay no (by simpa [N.depth] using cap)
  refine ⟨v,f,r,z.move r,r.paid,P,u,eq,small,a,?_,?_⟩
  · rw [extend_inst]
    simp only [No,N.map_dual,N.map_map,Option.map_comp_map,fixed_initial] at t
    simpa only [N.inst,N.map_dual,N.dual_dual] using t
  intro V
  obtain ⟨P',eq',_,same⟩ := goal_witness V Q initial
  rw [eq] at eq'; cases eq'
  rw [N.holds_map,Function.id_comp,← same]

def Reach (B : Body) (o : OrderD) (ρ : Valuation) (Q : Declared.Order)
    (d : Tree F false true [goal Q]) (i L m : ℕ) (w u : World) (A : N Obj) :=
  ∃ v f, Step o ρ w v L (L+1+m) f ∧
    ((Yes B o ρ v ((goal Q).map initial) ∧ ∃ g, Step o ρ v u L (L+1) g ∧
      ∃ (P : N (Option Bool)) (x : Obj), goal Q = .quant true P ∧ P.SmallN ∧ Avail u x ∧
        Yes B o ρ u (P.map (extend initial x)) ∧ A = P.dual.map (extend initial x) ∧
        ∀ V : Relation Obj, N.Holds V id (P.map (extend initial x)) ↔ R4Logic.root V Q x) ∨
     (Visit B o ρ Q i L d initial v ∧ Walk B o ρ Q i L u A d initial v))

def Challenge (B : Body) (o : OrderD) (ρ : Valuation) (Q : Declared.Order)
    (d : Tree F false true [goal Q]) (i L m : ℕ) (w : World) :=
  ∃ u A, Observed B o ρ Q F i L u A ∧ Reach B o ρ Q d i L m w u A

theorem forget {d : Tree F false true [goal Q]} {m : ℕ}
    (a : Challenge B o ρ Q d i L m w) : Atomic B o Q F L := by
  obtain ⟨u,A,⟨c,p,j,_,t⟩,_⟩ := a
  exact ⟨ρ,i,u,A,c,p,j,t⟩

theorem rooted {m : ℕ} (d : Tree F false true [goal Q])
    (ht : d.height+1 < m) (cuts : d.cuts < m) (budget : width Q m ≤ L)
    (z : Core B o ρ Q i L w) (pay : Pay w (bank L (L+1+m+1))) :
    Challenge B o ρ Q d i L m w := by
  have cap : (goal Q).depth ≤ L := by unfold R5KFairCompile.width at budget; omega
  obtain ⟨v,f,h,t|t⟩ := decideN B z.lose pay (A := (goal Q).map initial) (by rwa [N.depth_map])
  · rw [N.map_map,fixed_initial] at t
    obtain ⟨u,g,k,c,p,P,x,e,s,a,y,r⟩ := matrixStep (k := L+1) (z.move h)
      (h.paid.lower (by unfold bank; omega)) t cap
    have small : P.dual.depth ≤ L := by rw [e,N.depth] at cap; rw [N.depth_dual]; omega
    have n : No B o ρ u (P.dual.map (extend initial x)) := by rwa [No,N.map_dual,N.dual_dual]
    refine ⟨u,_,⟨c,p,.root P x e s a,n,track _ c.lose p small (Nat.lt_succ_of_le small) ?_ n⟩,
      v,f,h,.inl ⟨t,g,k,P,x,e,s,a,y,rfl,r⟩⟩
    intro j; cases j with
    | none => exact a
    | some j => intro _ b; cases b
  rw [N.map_map,fixed_initial] at t
  have st : State B o ρ Q i L v initial false true [goal Q] := by
    refine ⟨z.move h,fun x y j => ?_,rfl,rfl,?_,?_⟩
    · cases j
    · intro A r; obtain rfl := List.mem_singleton.mp r; exact cap
    intro A r; obtain rfl := List.mem_singleton.mp r; exact t
  obtain ⟨u,A,j,r⟩ := followTree d (by unfold R5KFairCompile.width at budget; omega) st
    (h.paid.lower (by unfold bank; omega))
  exact ⟨u,A,j,v,f,h,.inr r⟩
end R5KFairAudit
