import R5KFairInductionLoop

/-! Local failure of bounded induction on a single available domain. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairInduction
open R5KFairCompile hiding member
open Function R5KLogic R5KLowerGap R5KFairAxioms
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KLowerRestart.FairRun (X graph)
variable {w v : World} {o : OrderD} {ρ : Valuation} {k L i : ℕ} {τ : ℕ → Obj}
  {Q : Declared.Order} {F : Set Formula} {q : Formula} {x : Obj}

abbrev Bad (τ : ℕ → Obj) (q : Formula) (x : Obj) := ¬Sat (update τ 0 x) q

theorem shift_bad {f : X → X} {n : ℕ} (r : Keep w v n f) (a : Ready w τ) (u : Avail w x)
    (m : Matrix true q) (h : Bad τ q x) : Bad (shift f ∘ τ) q (shift f x) := by
  have t := moved (ready_update a 0 u) r (.neg m) h
  rw [comp_update] at t; exact t

theorem not_point (a : Ready w τ) (m : Matrix true q) (h : Bad τ q (τ 1)) :
    ¬Trace body o ρ L k w (tr τ false (atPoint q)) := by
  cases k with
  | zero => simp [Trace]
  | succ k =>
    rw [atPoint,tr,Trace]
    rintro ⟨v,f,y,r,b,t⟩
    rw [tr_map,map_lift,tr_inst] at t
    refine plain (ready_update (shift_ready a r.toKeep) 0 b) (.neg (.both (.eq _ _) m)) ?_ t
    rw [Sat,Formula.Real,Formula.Real,Formula.Real,update_self,update_of_ne (by decide : (1 : ℕ) ≠ 0)]
    rintro ⟨rfl,p⟩
    exact shift_bad r.toKeep a (a 1) m h p

/-- The two alternatives at a failed universal challenge both refer back to x.
The equality in atPoint is checked after the second transport. -/
theorem descends (a : Ready w τ) (m : Matrix true q) (fr : ¬q.free false 1)
    (t : Trace body o ρ L k w (tr τ false (progress q))) (u : Avail w x) (h : Bad τ q x) :
    ∃ y, member y x ∧ Bad τ q y := by
  by_contra! none
  let σ := update τ 1 x
  have b := ready_update a 1 u
  have prev : Sat σ (every 0 1 q) := by
    simp only [Sat,every_real (by decide : (0 : ℕ) ≠ 1),σ,update_self,
      update_comm (show (1 : ℕ) ≠ 0 by decide),Formula.real_update fr]
    exact fun y e => none y e
  have bad : Bad σ q (σ 1) := by
    simp only [Bad,Sat,σ,update_self,update_comm (show (1 : ℕ) ≠ 0 by decide),Formula.real_update fr]
    exact h
  cases k with
  | zero => simp [Trace] at t
  | succ k =>
    rw [progress,Formula.all,tr,tr,Bool.not_false,Trace] at t
    obtain ⟨v,f,j,t⟩ := t x u
    rw [tr_inst,tr_map,tr,Bool.not_true] at t
    cases k with
    | zero => simp [Trace] at t
    | succ k =>
      rw [Formula.imp,tr,tr,Bool.not_false,Trace] at t
      obtain ⟨_,g,r,t|t⟩ := t <;> rw [tr_map] at t
      · rw [pred_tr] at t
        have sm := every_small (by decide : (0 : ℕ) ≠ 1) m
        exact plain (shift_ready (shift_ready b j.toKeep) r.toKeep) sm
          (moved (shift_ready b j.toKeep) r.toKeep sm (moved b j.toKeep sm prev)) t
      exact not_point (shift_ready (shift_ready b j.toKeep) r.toKeep) m
        (shift_bad r.toKeep (shift_ready b j.toKeep) (shift_ready b j.toKeep 1) m
          (shift_bad j.toKeep b (b 1) m bad)) t

/-- All counterexamples and all of their chosen predecessors live in one world. -/
structure Failure (w : World) (τ : ℕ → Obj) (q : Formula) : Prop where
  ready : Ready w τ
  some : ∃ x, Avail w x ∧ Bad τ q x
  down : ∀ x, Avail w x → Bad τ q x → ∃ y, member y x ∧ Bad τ q y

theorem Failure.noAcc (s : Failure w τ q) (u : Avail w x) (h : Bad τ q x) : ¬Acc member x := by
  intro acc
  induction acc with
  | intro x _ ih =>
    obtain ⟨y,l,b⟩ := s.down x u h
    exact ih y l (R5KFairAxioms.down u l) b

theorem acc_num (n : ℕ) : Acc member (num n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    constructor
    intro x e
    obtain ⟨j,l,rfl⟩ := (num_mem _ _).mp e
    exact ih _ l

theorem acc_zero : Acc member (atom 0) := by
  constructor
  intro x e
  obtain ⟨n,rfl⟩ := (omega_iff x).mp e
  exact acc_num n

theorem acc_one : Acc member (atom 1) := by
  constructor
  intro x e
  rcases (large_iff x).mp e with rfl|⟨n,rfl⟩
  · exact acc_zero
  exact acc_num n

theorem Failure.chain (s : Failure w τ q) :
    ∃ f : ℕ → Obj, ∀ n, Avail w (f n) ∧ Bad τ q (f n) ∧ ¬Acc member (f n) ∧
      f n ∉ W ∧ member (f (n+1)) (f n) := by
  let T := {x : Obj // Avail w x ∧ Bad τ q x}
  have step (x : T) : ∃ y : T, member y.val x.val := by
    obtain ⟨y,l,h⟩ := s.down _ x.property.1 x.property.2
    exact ⟨⟨y,R5KFairAxioms.down x.property.1 l,h⟩,l⟩
  choose next lt using step
  obtain ⟨z,a,b⟩ := s.some
  let u (n : ℕ) := next^[n] (⟨z,a,b⟩ : T)
  refine ⟨fun n => (u n).val,fun n => ?_⟩
  have no := s.noAcc (u n).property.1 (u n).property.2
  refine ⟨(u n).property.1,(u n).property.2,no,?_,?_⟩
  · rintro ⟨i,e⟩; change num i = (u n).val at e; exact no (e ▸ acc_num i)
  simp only [u,iterate_succ_apply']; exact lt _

end R5KFairInduction
