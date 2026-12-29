import R5KFairParametersConflict

/-! The conflicting source has an actual paid negative decision. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairParameters.Conflict
open R5KFairCompile Function R5KLogic R5KLowerGap R5KWorlds
open R5KFairFamilies (allZero zero_ready withOmega Ready)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
variable {w : World} {o : OrderD} {ρ : Valuation} {k L : ℕ}

theorem standard : Standard rel (atom 0) (atom 1) num :=
  ⟨num_inj,num_mem,omega_iff,large_iff⟩

theorem gap {b : Obj} (a : Avail w b) : ¬ Gathers rel (atom 0) b := by
  intro g
  let σ := update allZero 1 b
  obtain ⟨f,_,h⟩ := represent (w := w) (tame_selected cut_small σ)
    (fun _ m => down (y := σ 1) (ready_update (zero_ready w) 1 a 1) m.1)
  apply no_test f
  apply forces_test standard g
  intro z
  exact (h z).trans (and_congr (by simp [σ,Reduct.Mem,rel]) (by
    simpa [σ,allZero] using (trim_read (V := rel) (σ := σ) z)))

theorem point (w : World) {x : Obj} (h : member x (atom 0)) :
    ∃ z, Avail w z ∧ Holds request allZero x z := by
  obtain ⟨i,rfl⟩ := (omega_iff _).mp h
  have a : Avail w (value (atom 0) num i) := by
    cases i with
    | zero => exact zero_ready w 2
    | succ i => exact num_avail _ _
  obtain ⟨s,j,u⟩ := pairing (num_avail w i) (num_avail w i)
  obtain ⟨d,k,v⟩ := pairing (num_avail w i) a
  obtain ⟨z,l,e⟩ := pairing j k
  exact ⟨_,l,(request_read (V := rel) (σ := allZero) _ _).mpr
    ((standard.iff i z).mpr ⟨_,_,u,v,e⟩)⟩

theorem left_ok : ¬Trace body o ρ L k w (tr allZero true
    (.all 0 ((bel 0 2).imp (.ex 1 request)))) := by
  cases k with
  | zero => simp [Trace]
  | succ k =>
    rw [Formula.all,tr,tr,Bool.not_true,Trace]
    rintro ⟨v,g,x,t,a,h⟩
    rw [tr_map,map_lift,tr_inst,show shift g ∘ allZero = allZero from rfl] at h
    cases k with
    | zero => simp [Trace] at h
    | succ k =>
      rw [tr,Bool.not_false,Formula.imp,tr,tr,Bool.not_true,Trace] at h
      by_cases m : member x (atom 0)
      · obtain ⟨u,j,r,d⟩ := h _ (.inr rfl)
        rw [tr_map,comp_update,show shift j ∘ allZero = allZero from rfl] at d
        have moved := (stable r.toKeep a (zero_ready v 2)).mpr m
        exact exists_plain (ready_update (zero_ready u) 0 (available r.toKeep a)) small (point u moved) d
      obtain ⟨u,j,r,d⟩ := h _ (.inl rfl)
      rw [tr_map,comp_update,show shift j ∘ allZero = allZero from rfl] at d
      apply plain (ready_update (zero_ready u) 0 (available r.toKeep a)) (.neg (.mem 0 2)) _ d
      simp [Sat,Formula.Real,bel,allZero,rel]
      exact fun b => m ((stable r.toKeep a (zero_ready v 2)).mp b)

theorem right_bad : ¬Trace body o ρ L k w (tr allZero false
    (.ex 3 (.all 0 ((bel 0 2).imp (bounded 1 3 request))))) := by
  cases k with
  | zero => simp [Trace]
  | succ k =>
    rw [tr,Trace]
    rintro ⟨v,g,z,t,a,h⟩
    rw [tr_map,map_lift,tr_inst,show shift g ∘ allZero = allZero from rfl] at h
    have mat := Matrix.neg (every_small (by decide : (0 : ℕ) ≠ 2) (Matrix.bd 1 3 (by decide) small))
    apply plain (ready_update (zero_ready v) 3 a) mat _ h
    simp (disch := decide) only [Sat,Formula.Real,every_real,bounded,bel,update_self,update_of_ne,
      update_comm (show (3 : ℕ) ≠ 0 by decide),update_comm (show (3 : ℕ) ≠ 1 by decide),
      Formula.real_update fresh]
    intro b; apply gap a
    intro x m
    obtain ⟨y,h,d⟩ := b x m
    exact ⟨_,h,(request_read (V := rel) (σ := allZero) x y).mp d⟩

theorem no_dual : ¬Trace body o ρ L k w (tr allZero false (Schema.collect request)) := by
  cases k with
  | zero => simp [Trace]
  | succ k =>
    rw [Schema.collect,Formula.imp,tr,tr,Bool.not_false,Trace]
    rintro ⟨_,g,_,h|h⟩ <;> rw [tr_map,show shift g ∘ allZero = allZero from rfl] at h
    · exact left_ok h
    exact right_bad h

abbrev problem := Schema.collect request

theorem problem_size : size problem = 20 := rfl

theorem depth_false (p : Formula) : (tr id false p).depth = size p := by
  rw [← show (tr id true p).dual = tr id false p from tr_dual _ _ _,N.depth_dual]; rfl

theorem negative (l : Lose o ρ w) (d : size problem ≤ L) (b : size problem < k)
    (pay : Pay w (bank L (k+1))) : ∃ v f, Step o ρ w v L k f ∧
      No body o ρ v (tr allZero true problem) ∧ Trace body o ρ L k v (tr allZero true problem) := by
  have e (s : Bool) : (tr id s problem).map allZero = tr allZero s problem := by rw [tr_map,comp_id]
  obtain ⟨v,g,t,r⟩ := decideN body l pay (A := tr allZero true problem) (by rw [← e,N.depth_map]; exact d)
  rw [tr_map,show shift g ∘ allZero = allZero from rfl] at r
  have no : No body o ρ v (tr allZero true problem) := by
    apply r.resolve_left; intro h
    apply no_dual (w := v) (o := o) (ρ := ρ) (L := L) (k := k)
    change Trace _ _ _ _ _ _ (tr _ false problem)
    rw [← e]
    apply track _ t.lose t.paid
    · rw [depth_false]; exact d
    · rw [depth_false]; exact b
    · exact zero_ready _
    rwa [e,No,tr_dual]
  refine ⟨v,g,t,no,?_⟩
  rw [← e] at no ⊢
  exact track _ t.lose t.paid d b (zero_ready v) no

theorem paid_exit {Q : Declared.Order} {F : Set Formula} {i : ℕ} (m : problem ∈ F)
    (z : Core body o ρ Q i L w) (d : 20 ≤ L) (b : 21 ≤ k) (pay : Pay w (bank L (k+1))) :
    ∃ v, Core body o ρ Q i L v ∧ Pay v (bank L k) ∧ Leaf F body o ρ v ∧
      No body o ρ v (tr allZero true problem) ∧ Trace body o ρ L k v (tr allZero true problem) ∧
      ∀ σ, Ready v σ → ¬No body o ρ v (tr σ true (Schema.collect withOmega)) := by
  obtain ⟨v,_,t,n,h⟩ := negative z.lose (problem_size.trans_le d) (by rw [problem_size]; omega) pay
  exact ⟨v,z.move t,t.paid,.source _ m source _ (zero_ready v) n,n,h,
    fun _ => safe_omega.closed t.lose t.paid (by rw [R5KFairFamilies.double_size]; omega)
      (by rw [R5KFairFamilies.double_size]; omega)⟩

end R5KFairParameters.Conflict
