import R5KFairSelectCash

/-! Keep the endpoint of every actual tree traversal available for later decisions. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairSelect
open R5KFairEscape R5KFairSimultaneous R5KFairAudit R5KFairCompile R5KLogic R5KLowerGap
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic Function
open R5KLowerRestart.FairRun (X)
variable {F : Set Formula} {α : Type} {a c : α} {Γ : List (N α)} {σ : α → Obj}
  {B : Body} {o : OrderD} {ρ : Valuation} {Q : Declared.Order} {w u v : World}
  {i L q k n : ℕ} {f g : X → X}

def LocalWalk (B : Body) (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (i L : ℕ)
    (d : Tree F a c Γ) (σ : α → Obj) (w : World) :=
  ∃ A, Observed B o ρ Q F i L w A ∧ Visit B o ρ Q i L d σ w ∧ Walk B o ρ Q i L w A d σ w

theorem visit (d : Tree F a c Γ) (z : State B o ρ Q i L w σ a c Γ)
    (room : bank L (L+1+d.height+1) ≤ q) (h : Pass o ρ w u q f) :
    Visit B o ρ Q i L d (shift f ∘ σ) u :=
  ⟨z.move (asStep h (k := 0) (by unfold bank at *; omega)),h.paid.lower room⟩

theorem walk (d : Tree F a c Γ) (cut : d.cuts ≤ L) (z : State B o ρ Q i L w σ a c Γ)
    (room : bank L (L+1+d.height+1) ≤ q) (cash : Funds w q (n+d.height)) :
    ∃ v f, Pass o ρ w v q f ∧ Funds v q n ∧ ∀ u g, Pass o ρ v u q g →
      LocalWalk B o ρ Q i L d (shift (g ∘ f) ∘ σ) u := by
  induction d generalizing w with
  | ident A =>
    have x := z.no _ List.mem_cons_self
    have y := z.no _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [N.map_dual] at y
    exact (conflict z.lose x y).elim
  | refl a => exact (noRefl z.lose (cash.pay.lower room) (x := σ a) (B := B) (z.no _ List.mem_cons_self)).elim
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
    refine ⟨_,_,same z.lose cash.pay,cash.lower (by omega),fun u g h => ?_⟩
    rw [comp_id]
    obtain ⟨z,paid⟩ := visit _ z room h
    have cap := z.cap _ List.mem_cons_self
    have n := z.no _ List.mem_cons_self
    have pay : Pay u (bank L (L+1)) := paid.lower (by unfold bank; omega)
    have trc := track _ z.lose pay cap (Nat.lt_succ_of_le cap) z.ready n
    rw [tr_map] at n trc
    refine ⟨_,⟨z.toCore,pay,.source p mem base _ (fun j => z.ready (τ j)),n,trc⟩,⟨z,paid⟩,?_⟩
    rw [Walk]; exact ⟨rfl,τ,rfl,rfl⟩
  | good =>
    refine ⟨_,_,same z.lose cash.pay,cash.lower (by omega),fun u g h => ?_⟩
    rw [comp_id]
    obtain ⟨z,paid⟩ := visit _ z room h
    have cap := z.cap _ List.mem_cons_self
    have n := z.no _ List.mem_cons_self
    have pay : Pay u (bank L (L+1)) := paid.lower (by unfold bank; omega)
    have trc := track _ z.lose pay cap (Nat.lt_succ_of_le cap) z.ready n
    rw [tr_map,seed_map,z.small,z.large] at n trc
    refine ⟨_,⟨z.toCore,pay,.good,n,trc⟩,⟨z,paid⟩,?_⟩
    rw [Walk,z.small,z.large]; exact ⟨rfl,rfl⟩
  | test t =>
    refine ⟨_,_,same z.lose cash.pay,cash.lower (by omega),fun u g h => ?_⟩
    rw [comp_id]
    obtain ⟨z,paid⟩ := visit _ z room h
    have cap := z.cap _ List.mem_cons_self
    have n := z.no _ List.mem_cons_self
    have pay : Pay u (bank L (L+1)) := paid.lower (by unfold bank; omega)
    have trc := track _ z.lose pay cap (Nat.lt_succ_of_le cap) z.ready n
    rw [tr_map,Function.comp_update,seed_map,z.small,z.large] at n trc
    refine ⟨_,⟨z.toCore,pay,.test _ (z.ready t),n,trc⟩,⟨z,paid⟩,?_⟩
    rw [Walk,z.small,z.large]; exact ⟨rfl,rfl⟩
  | weak sub _ ih =>
    have r := room
    rw [Tree.height] at r cash
    obtain ⟨v,f,h,c,p⟩ := ih cut (z.sub sub) (by unfold bank at *; omega) (cash.lower (by omega))
    refine ⟨v,f,h,c,fun u g j => ?_⟩
    obtain ⟨A,t,x⟩ := p u g j
    exact ⟨A,t,visit _ z room (join h j),by rw [Walk]; exact x⟩
  | both _ _ ih jh =>
    have r := room
    rw [Tree.height,← Nat.add_assoc] at cash
    rw [Tree.height] at r
    have price : bank L 1 ≤ q := by unfold bank at *; omega
    rw [Tree.cuts] at cut
    have d := z.cap _ List.mem_cons_self
    have t := z.no _ List.mem_cons_self
    rw [N.map] at t
    obtain ⟨_,f,s,money,e|e⟩ := both z.lose cash t (by simpa only [N.depth,N.depth_map] using d) price
    · rw [N.depth] at d
      rw [N.map_map] at e
      obtain ⟨v,g,moveTo,pay,run⟩ := ih
        (by omega) ((z.tail.move (asStep s (k := 0) price)).cons (by omega) e)
        (by unfold bank at *; omega) (money.lower (by omega))
      refine ⟨_,_,join s moveTo,pay,fun y j next => ?_⟩
      obtain ⟨A',obs,rest⟩ := run y j next
      refine ⟨A',obs,visit _ z room (join (join s moveTo) next),?_⟩
      rw [Walk]
      refine ⟨_,_,still next.lose (next.paid.lower (by unfold bank at *; omega)),?_⟩
      rw [shift_id,id_comp]
      simp only [← shift_comp,comp_assoc] at rest ⊢
      exact .inl rest
    rw [N.depth] at d
    rw [N.map_map] at e
    obtain ⟨v,g,moveTo,pay,run⟩ := jh
      (by omega) ((z.tail.move (asStep s (k := 0) price)).cons (by omega) e)
      (by unfold bank at *; omega) (money.lower (by omega))
    refine ⟨_,_,join s moveTo,pay,fun y j next => ?_⟩
    obtain ⟨A',obs,rest⟩ := run y j next
    refine ⟨A',obs,visit _ z room (join (join s moveTo) next),?_⟩
    rw [Walk]
    refine ⟨_,_,still next.lose (next.paid.lower (by unfold bank at *; omega)),?_⟩
    rw [shift_id,id_comp]
    simp only [← shift_comp,comp_assoc] at rest ⊢
    exact .inr rest
  | left _ ih =>
    have r := room
    rw [Tree.height,← Nat.add_assoc] at cash
    rw [Tree.height] at r
    have price : bank L 1 ≤ q := by unfold bank at *; omega
    have d := z.cap _ List.mem_cons_self
    have t := z.no _ List.mem_cons_self
    rw [N.map] at t
    obtain ⟨_,f,s,money,e⟩ := takeOr z.lose cash t (by simpa only [N.depth,N.depth_map] using d) (.inl rfl) price
    rw [N.depth] at d
    rw [N.map_map] at e
    obtain ⟨v,g,moveTo,pay,run⟩ := ih
      cut ((z.tail.move (asStep s (k := 0) price)).cons (by omega) e)
      (by unfold bank at *; omega) (money.lower (by omega))
    refine ⟨_,_,join s moveTo,pay,fun y j next => ?_⟩
    obtain ⟨A',obs,rest⟩ := run y j next
    refine ⟨A',obs,visit _ z room (join (join s moveTo) next),?_⟩
    rw [Walk]
    refine ⟨_,_,still next.lose (next.paid.lower (by unfold bank at *; omega)),?_⟩
    rw [shift_id,id_comp]
    simp only [← shift_comp,comp_assoc] at rest ⊢
    exact rest
  | right _ ih =>
    have r := room
    rw [Tree.height,← Nat.add_assoc] at cash
    rw [Tree.height] at r
    have price : bank L 1 ≤ q := by unfold bank at *; omega
    have d := z.cap _ List.mem_cons_self
    have t := z.no _ List.mem_cons_self
    rw [N.map] at t
    obtain ⟨_,f,s,money,e⟩ := takeOr z.lose cash t (by simpa only [N.depth,N.depth_map] using d) (.inr rfl) price
    rw [N.depth] at d
    rw [N.map_map] at e
    obtain ⟨v,g,moveTo,pay,run⟩ := ih
      cut ((z.tail.move (asStep s (k := 0) price)).cons (by omega) e)
      (by unfold bank at *; omega) (money.lower (by omega))
    refine ⟨_,_,join s moveTo,pay,fun y j next => ?_⟩
    obtain ⟨A',obs,rest⟩ := run y j next
    refine ⟨A',obs,visit _ z room (join (join s moveTo) next),?_⟩
    rw [Walk]
    refine ⟨_,_,still next.lose (next.paid.lower (by unfold bank at *; omega)),?_⟩
    rw [shift_id,id_comp]
    simp only [← shift_comp,comp_assoc] at rest ⊢
    exact rest
  | ex x _ ih =>
    have r := room
    rw [Tree.height,← Nat.add_assoc] at cash
    rw [Tree.height] at r
    have price : bank L 1 ≤ q := by unfold bank at *; omega
    have d := z.cap _ List.mem_cons_self
    have t := z.no _ List.mem_cons_self
    rw [N.map] at t
    obtain ⟨_,f,s,money,e⟩ := takeEx z.lose cash t (by simpa only [N.depth,N.depth_map] using d) (z.ready x) price
    rw [N.depth] at d
    rw [← map_inst,N.map_map] at e
    obtain ⟨v,g,moveTo,pay,run⟩ := ih
      cut ((z.tail.move (asStep s (k := 0) price)).cons (by rw [N.inst,N.depth_map]; omega) e)
      (by unfold bank at *; omega) (money.lower (by omega))
    refine ⟨_,_,join s moveTo,pay,fun y j next => ?_⟩
    obtain ⟨A',obs,rest⟩ := run y j next
    refine ⟨A',obs,visit _ z room (join (join s moveTo) next),?_⟩
    rw [Walk]
    refine ⟨_,_,still next.lose (next.paid.lower (by unfold bank at *; omega)),?_⟩
    rw [shift_id,id_comp]
    simp only [← shift_comp,comp_assoc] at rest ⊢
    exact rest
  | all _ ih =>
    have r := room
    rw [Tree.height,← Nat.add_assoc] at cash
    rw [Tree.height] at r
    have price : bank L 1 ≤ q := by unfold bank at *; omega
    have d := z.cap _ List.mem_cons_self
    have t := z.no _ List.mem_cons_self
    rw [N.map] at t
    obtain ⟨_,f,s,money,u,m,e⟩ := every z.lose cash t (by simpa only [N.depth,N.depth_map] using d) price
    rw [N.depth] at d
    rw [N.map_map,Option.map_comp_map,← extend_inst] at e
    obtain ⟨v,g,moveTo,pay,run⟩ := ih
      cut (((z.tail.move (asStep s (k := 0) price)).eigen u m).cons (by omega) e)
      (by unfold bank at *; omega) (money.lower (by omega))
    refine ⟨_,_,join s moveTo,pay,fun y j next => ?_⟩
    obtain ⟨A',obs,rest⟩ := run y j next
    refine ⟨A',obs,visit _ z room (join (join s moveTo) next),?_⟩
    rw [Walk]
    refine ⟨_,_,_,still next.lose (next.paid.lower (by unfold bank at *; omega)),available (join moveTo next).toKeep m,?_⟩
    rw [shift_id,id_comp]
    simp only [← shift_comp,comp_assoc] at rest ⊢
    have eq : shift j ∘ shift g ∘ R5KLogic.extend (shift f ∘ σ) u =
        R5KLogic.extend (shift j ∘ shift g ∘ shift f ∘ σ) ((shift j ∘ shift g) u) := by
      funext t; cases t <;> rfl
    rw [eq] at rest
    exact rest
  | @cut _ _ _ _ A _ _ ih jh =>
    have r := room
    rw [Tree.height,← Nat.add_assoc] at cash
    rw [Tree.height] at r
    have price : bank L 1 ≤ q := by unfold bank at *; omega
    rw [Tree.cuts] at cut
    obtain ⟨_,f,s,money,e|e⟩ := choose B z.lose cash (A := A.map σ) (by rw [N.depth_map]; unfold bank at *; omega)
    · rw [N.map_map] at e
      rw [← N.dual_dual (A.map _)] at e
      rw [← N.map_dual] at e
      obtain ⟨v,g,moveTo,pay,run⟩ := jh
        (by omega) ((z.move (asStep s (k := 0) price)).cons (by rw [N.depth_dual]; omega) e)
        (by unfold bank at *; omega) (money.lower (by omega))
      refine ⟨_,_,join s moveTo,pay,fun y j next => ?_⟩
      obtain ⟨A',obs,rest⟩ := run y j next
      refine ⟨A',obs,visit _ z room (join (join s moveTo) next),?_⟩
      rw [Walk]
      refine ⟨_,_,still next.lose (next.paid.lower (by unfold bank at *; omega)),?_⟩
      rw [shift_id,id_comp]
      simp only [← shift_comp,comp_assoc] at rest ⊢
      exact .inr rest
    rw [N.map_map] at e
    obtain ⟨v,g,moveTo,pay,run⟩ := ih
      (by omega) ((z.move (asStep s (k := 0) price)).cons (by omega) e)
      (by unfold bank at *; omega) (money.lower (by omega))
    refine ⟨_,_,join s moveTo,pay,fun y j next => ?_⟩
    obtain ⟨A',obs,rest⟩ := run y j next
    refine ⟨A',obs,visit _ z room (join (join s moveTo) next),?_⟩
    rw [Walk]
    refine ⟨_,_,still next.lose (next.paid.lower (by unfold bank at *; omega)),?_⟩
    rw [shift_id,id_comp]
    simp only [← shift_comp,comp_assoc] at rest ⊢
    exact .inl rest

end R5KFairSelect
