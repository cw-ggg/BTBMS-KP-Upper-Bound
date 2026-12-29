import R5KFairMobileUnionPath
set_option autoImplicit false
noncomputable section
namespace R5KFairMobileUnion
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobile
open R5KLowerRestart.FairRun (X graph)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairAudit R5KFairSimultaneous R5KFairSelect
variable {α : Type} {w v u : World} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {i L m k n q : ℕ} {f g : X → X} {x : X} {A : N α} {σ : α → U} {τ : α → Obj}
  {a c : α} {F : Set Formula} {Γ : List (N α)} {s : Site} {r : List Bool}
open R5KFairEscape (Cap still)
variable {η : ℕ → U} {δ : ℕ → Obj} {d : Tree F a c Γ}

theorem Path.miss (t : Path s η d r σ) : FalseAt σ Γ := by
  cases d <;> rw [Path] at t <;> first | exact t.1 | contradiction

theorem realize (j : Diagram o ρ L v) (z : Core body o ρ Q i L v) (d : Tree F a c Γ)
    (t : Path s η d r σ) (sm : σ a = base 0) (lg : σ c = base 1)
    (cap : Cap L Γ) (cut : d.cuts ≤ L) (pay : Pay v (bank L (L+1+d.height+1))) :
    Visit body o ρ Q i L d (code σ) v ∧ History body o ρ Q i L v s (code η) d r (code σ) v ∧
      size s.2 ≤ L := by
  induction d generalizing r
  all_goals try solve | simp [Path] at t
  all_goals
    refine ⟨⟨?_,pay⟩,?_⟩
    · exact
        ⟨z,ready v _,by rw [code,sm,show index.symm (base 0) = 0 from index.symm_apply_eq.mpr index_zero.symm],
        by rw [code,lg,show index.symm (base 1) = 1 from index.symm_apply_eq.mpr index_one.symm],cap,
        fun A m => j.negative (cap A m) (t.miss A m)⟩

    rw [Path] at t
    rw [History]

  case source =>
    obtain ⟨_,rfl,θ,rfl,rfl⟩ := t
    exact ⟨⟨rfl,rfl,θ,rfl,rfl⟩,by simpa only [depth_tr] using cap _ List.mem_cons_self⟩
  case weak sub d ih =>
    rw [Tree.height] at pay
    obtain ⟨b,p,h⟩ := ih t.2 sm lg (fun _ e => cap _ (sub e)) cut (pay.lower (by unfold bank; omega))
    exact ⟨⟨b,p⟩,h⟩
  all_goals try
    rename_i ih jh
    rw [Tree.height] at pay
    rw [Tree.cuts] at cut
    rcases t.2 with a|a
    · obtain ⟨b,p,h⟩ := ih a sm lg (by
        intro A m; rcases List.mem_cons.mp m with rfl|m
        · first | (have h' := cap _ List.mem_cons_self; rw [N.depth] at h'; omega) | omega
        first | exact cap _ (List.mem_cons_of_mem _ m) | exact cap _ m) (by omega) (pay.lower (by unfold bank; omega))
      refine ⟨⟨_,_,still z.lose (pay.lower (by unfold bank; omega)),?_⟩,h⟩
      rw [shift_id,id_comp]; exact .inl ⟨b,p⟩
    obtain ⟨b,p,h⟩ := jh a sm lg (by
      intro A m; rcases List.mem_cons.mp m with rfl|m
      · first | (have h' := cap _ List.mem_cons_self; rw [N.depth] at h'; omega) | (rw [N.depth_dual]; omega)
      first | exact cap _ (List.mem_cons_of_mem _ m) | exact cap _ m) (by omega) (pay.lower (by unfold bank; omega))
    refine ⟨⟨_,_,still z.lose (pay.lower (by unfold bank; omega)),?_⟩,h⟩
    rw [shift_id,id_comp]; exact .inr ⟨b,p⟩
  case all d ih =>
    rw [Tree.height] at pay
    obtain ⟨y,a⟩ := t.2
    obtain ⟨b,p,h⟩ := ih a sm lg (by
      intro A m; rcases List.mem_cons.mp m with rfl|m
      · have h' := cap _ List.mem_cons_self; rw [N.depth] at h'; omega
      obtain ⟨D,g,rfl⟩ := List.mem_map.mp m
      rw [N.depth_map]; exact cap _ (List.mem_cons_of_mem _ g)) cut (pay.lower (by unfold bank; omega))
    refine ⟨⟨_,_,atom (index.symm y),still z.lose (pay.lower (by unfold bank; omega)),⟨(by intro _ m; cases m),?_⟩⟩,h⟩
    rw [shift_id,id_comp]
    have eq {β} (σ : β → U) : code (R5KLogic.extend σ y) = R5KLogic.extend (code σ) (atom (index.symm y)) := by
      funext i; cases i <;> rfl
    rw [← eq]; exact ⟨b,p⟩
  all_goals
    rename_i ih
    rw [Tree.height] at pay
    obtain ⟨b,p,h⟩ := ih t.2 sm lg (by
      intro A m; rcases List.mem_cons.mp m with rfl|m
      · have h' := cap _ List.mem_cons_self; rw [N.depth] at h'
        first | omega | (rw [N.inst,N.depth_map]; omega)
      exact cap _ (List.mem_cons_of_mem _ m)) cut (pay.lower (by unfold bank; omega))
    refine ⟨⟨_,_,still z.lose (pay.lower (by unfold bank; omega)),?_⟩,h⟩
    rw [shift_id,id_comp]; exact ⟨b,p⟩

variable {e : Tree F false true [goal Q]}

theorem replay (j : Diagram o ρ L v) (z : Core body o ρ Q i L v)
    (t : Path s η e [] init) (cap : (goal Q).depth ≤ L) (cut : e.cuts ≤ L)
    (pay : Pay v (bank L (L+1+e.height+1))) : Actual body o ρ Q e i L v s (code η) := by
  obtain ⟨b,p,h⟩ := realize j z e t rfl rfl (by simpa [Cap] using cap) cut pay
  rw [init_code] at b p
  obtain ⟨mem,src,base,n⟩ := t.data
  have a := ready v η
  have y : ¬N.Holds V η (tr id true s.2) := by
    rw [tr_real (R5KFairRegular.matrix base) η id (fun _ _ => False),comp_id]; exact n
  have neg := j.negative h y
  have fee : Pay v (bank L (L+1)) := pay.lower (by unfold bank; omega)
  have sc := track _ z.lose fee h (Nat.lt_succ_of_le h) a neg
  rw [tr_map,comp_id] at neg sc
  exact ⟨mem,⟨src,base,h,a,rfl⟩,⟨z,fee,.source _ src base _ a,neg,sc⟩,b,p⟩

/-- The static path condition is necessary even if the original run moves
and independent leaf parameters are not constant codes. -/
theorem address_iff (j : Diagram o ρ L v) (z : Core body o ρ Q i L v)
    (cap : (goal Q).depth ≤ L) (cut : e.cuts ≤ L) (pay : Pay v (bank L (L+1+e.height+1))) :
    (∃ δ, Actual body o ρ Q e i L v s δ) ↔ ∃ η, Path s η e [] init := by
  constructor
  · rintro ⟨_,a⟩
    obtain ⟨η,b,_⟩ := recover_root a.root a.path le_rfl
    exact ⟨η,b⟩
  rintro ⟨_,b⟩; exact ⟨_,replay j z b cap cut pay⟩
end R5KFairMobileUnion
