import R5KFairSimultaneous

/-! Transport a real history to the endpoint of a continuation. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairEscape
open R5KFairSimultaneous R5KFairAudit R5KFairAxioms R5KFairCompile R5KLogic R5KLowerGap
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic Function
open R5KLowerRestart.FairRun (X)
variable {F : Set Formula} {α : Type} {a c : α} {Γ : List (N α)} {σ : α → Obj}
  {B : Body} {o : OrderD} {ρ : Valuation} {Q : Declared.Order} {w u v : World}
  {i L U q m : ℕ} {f g : X → X} {s : Site} {τ : ℕ → Obj} {r : List Bool}

def Cap (L : ℕ) (Γ : List (N α)) := ∀ A ∈ Γ, A.depth ≤ L

theorem atEnd (d : Tree F a c Γ) (z : Visit B o ρ Q i U d σ w)
    (cap : Cap L Γ) (len : 5 ≤ L) (pay : Pay v (bank L (L+1+d.height+1)))
    (loss : Lose o ρ v) (low : bank L 1 ≤ q) (j : Keep w v q f) :
    Visit B o ρ Q i L d (shift f ∘ σ) v := by
  have h : State B o ρ Q i L w σ a c Γ :=
    ⟨⟨z.1.lose,len,z.1.num,z.1.bad⟩,z.1.ready,z.1.small,z.1.large,cap,z.1.no⟩
  exact ⟨h.move (k := 0) ⟨reduceKeep j low,loss,pay.lower (by unfold bank; omega)⟩,pay⟩

theorem still (l : Lose o ρ v) {n : ℕ} (p : Pay v (bank L n)) : Step o ρ v v L n id :=
  ⟨stay ..,l,p⟩

/-- Same site, transported leaf assignment and actual visits and steps. -/
theorem advance (d : Tree F a c Γ) (z : Visit B o ρ Q i U d σ w)
    (h : History B o ρ Q i U u s τ d r σ w) (cap : Cap L Γ) (cut : d.cuts ≤ L)
    (len : 5 ≤ L) (pay : Pay v (bank L (L+1+d.height+1))) (loss : Lose o ρ v)
    (low : bank L 1 ≤ q) (high : q ≤ bank U (U+1)) (post : Keep u v q g) :
    size s.2 ≤ L ∧ ∃ f, Keep w v q f ∧ Visit B o ρ Q i L d (shift f ∘ σ) v ∧
      History B o ρ Q i L v s (shift g ∘ τ) d r (shift f ∘ σ) v := by
  induction d generalizing w r with
  | ident | refl | subst | good | test => simp [History] at h
  | source p _ _ _ =>
    rw [History] at h
    obtain ⟨rfl,rfl,θ,rfl,rfl⟩ := h
    refine ⟨?_,_,post,atEnd _ z cap len pay loss low post,?_⟩
    · change size p ≤ L
      unfold size; rw [← N.depth_map θ,tr_map,comp_id]; exact cap _ List.mem_cons_self
    rw [History]; exact ⟨rfl,rfl,θ,rfl,rfl⟩
  | weak sub d ih =>
    rw [History] at h
    have pay' := pay
    rw [Tree.height] at pay'
    obtain ⟨b,f,k,t,j⟩ := ih h.1 h.2 (fun A e => cap _ (sub e)) cut
      (pay'.lower (by unfold bank; omega))
    exact ⟨b,f,k,atEnd _ z cap len pay loss low k,by rw [History]; exact ⟨t,j⟩⟩
  | both d e ih jh | cut _ d e ih jh =>
    rw [History] at h
    rw [Tree.cuts] at cut
    have pay' := pay
    rw [Tree.height] at pay'
    obtain ⟨b,f,k,j|j⟩ := h
    · have firstStep := reduceKeep k.toKeep (show q ≤ _ from high.trans (by unfold bank; omega))
      have repeatStep := still loss (pay'.lower (show bank L (L+1+max d.height e.height+1) ≤ _ from by unfold bank; omega))
      obtain ⟨b',g',k',t,a'⟩ := ih j.1 j.2 (by
          intro A m; rcases List.mem_cons.mp m with rfl|m
          · first | (have h' := cap _ List.mem_cons_self; rw [N.depth] at h'; omega) | omega
          first | exact cap _ (List.mem_cons_of_mem _ m) | exact cap _ m) (by omega) (pay'.lower (by unfold bank; omega))
      have all := chain firstStep k' le_rfl
      refine ⟨b',_,all,atEnd _ z cap len pay loss low all,?_⟩
      rw [History]
      refine ⟨_,_,repeatStep,?_⟩
      rw [shift_id,id_comp,← shift_comp,comp_assoc]
      exact .inl ⟨t,a'⟩
    · have firstStep := reduceKeep k.toKeep (show q ≤ _ from high.trans (by unfold bank; omega))
      have repeatStep := still loss (pay'.lower (show bank L (L+1+max d.height e.height+1) ≤ _ from by unfold bank; omega))
      obtain ⟨b',g',k',t,a'⟩ := jh j.1 j.2 (by
          intro A m; rcases List.mem_cons.mp m with rfl|m
          · first | (have h' := cap _ List.mem_cons_self; rw [N.depth] at h'; omega) | (rw [N.depth_dual]; omega)
          first | exact cap _ (List.mem_cons_of_mem _ m) | exact cap _ m) (by omega) (pay'.lower (by unfold bank; omega))
      have all := chain firstStep k' le_rfl
      refine ⟨b',_,all,atEnd _ z cap len pay loss low all,?_⟩
      rw [History]
      refine ⟨_,_,repeatStep,?_⟩
      rw [shift_id,id_comp,← shift_comp,comp_assoc]
      exact .inr ⟨t,a'⟩
  | left d ih | right d ih | ex _ d ih =>
    rw [History] at h
    have pay' := pay
    rw [Tree.height] at pay'
    obtain ⟨b,f,k,j,t⟩ := h
    obtain ⟨b',g',k',t',a'⟩ := ih j t (by
      intro A m; rcases List.mem_cons.mp m with rfl|m
      · have h' := cap _ List.mem_cons_self; rw [N.depth] at h'
        first | omega | (rw [N.inst,N.depth_map]; omega)
      exact cap _ (List.mem_cons_of_mem _ m)) cut (pay'.lower (by unfold bank; omega))
    have all := chain (reduceKeep k.toKeep (show q ≤ _ from high.trans (by unfold bank; omega))) k' le_rfl
    refine ⟨b',_,all,atEnd _ z cap len pay loss low all,?_⟩
    rw [History]
    refine ⟨_,_,still loss (pay'.lower (by unfold bank; omega)),?_⟩
    rw [shift_id,id_comp,← shift_comp,comp_assoc]
    exact ⟨t',a'⟩
  | all d ih =>
    rw [History] at h
    have pay' := pay
    rw [Tree.height] at pay'
    obtain ⟨b,f,x,k,ax,j,t⟩ := h
    obtain ⟨b',g',k',t',a'⟩ := ih j t (by
      intro A m; rcases List.mem_cons.mp m with rfl|m
      · have h' := cap _ List.mem_cons_self; rw [N.depth] at h'; omega
      obtain ⟨D,j,rfl⟩ := List.mem_map.mp m
      rw [N.depth_map]; exact cap _ (List.mem_cons_of_mem _ j)) cut (pay'.lower (by unfold bank; omega))
    have all := chain (reduceKeep k.toKeep (show q ≤ _ from high.trans (by unfold bank; omega))) k' le_rfl
    refine ⟨b',_,all,atEnd _ z cap len pay loss low all,?_⟩
    rw [History]
    refine ⟨_,_,_,still loss (pay'.lower (by unfold bank; omega)),available k' ax,?_⟩
    have eq : shift g' ∘ extend (shift f ∘ σ) x = extend (shift (g' ∘ f) ∘ σ) (shift g' x) := by
      rw [← shift_comp,comp_assoc]; funext y; cases y <;> rfl
    rw [shift_id,id_comp,← eq]
    exact ⟨t',a'⟩
end R5KFairEscape
