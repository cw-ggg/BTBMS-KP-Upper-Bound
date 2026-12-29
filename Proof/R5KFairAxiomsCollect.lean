import R5KFairAxiomsTrace

/-! Actual collectors and two failed source schemata. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairAxioms
open R5KFairCompile Function R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KLowerRestart.FairRun (X)
variable {w v : World} {f : X → X} {o : OrderD} {ρ : Valuation} {k L : ℕ}
  {τ : ℕ → Obj} {p : Formula} {t : Obj}

theorem movable (a : Avail w t) : ∃ z, Avail w z ∧ ∀ u g q, Keep w u q g →
    ∀ x, body u (H body o ρ u) x (shift g z) ↔ x = shift g t := by
  obtain ⟨z,r,h⟩ := pairing a a
  refine ⟨z,r,fun _ g _ j x => ⟨fun m => ?_,?_⟩⟩
  · obtain ⟨y,b,rfl⟩ := back j r m
    exact congrArg _ (or_self_iff.mp ((h y).mp b))
  rintro rfl
  exact (stable j a r).mpr ((h _).mpr (.inl rfl))

def Capped (p : Formula) := ∀ {w : World} {τ : ℕ → Obj}, Ready w τ →
  ∃ z, Avail w z ∧ ∀ x, member x (τ 2) → ∃ y, member y z ∧ Sat (update (update τ 0 x) 1 y) p

theorem trace_collect (a : Ready w τ) (m : Matrix true p) (fresh : ¬p.free false 3)
    (cap : Capped p) : ¬Trace body o ρ L k w (tr τ true (Schema.collect p)) := by
  cases k with
  | zero => simp [Trace]
  | succ k =>
    rw [Schema.collect,Formula.imp,tr,tr,Bool.not_true,Trace]
    intro trc
    obtain ⟨v,g,r,b⟩ := trc _ (.inr rfl)
    rw [tr_map] at b
    let σ := shift g ∘ τ
    have a' : Ready v σ := shift_ready a r.toKeep
    obtain ⟨z,h,c⟩ := cap a'
    have small := every_small (by decide : (0 : ℕ) ≠ 2) (Matrix.bd 1 3 (by decide) m)
    apply exists_plain (o := o) (ρ := ρ) (L := L) (k := k) (j := 3) a' small _ b
    refine ⟨z,h,?_⟩
    simp (disch := decide) only [Sat,every_real,bounded,bel,Formula.Real,update_self,update_of_ne,
      update_comm (show (3 : ℕ) ≠ 0 by decide),update_comm (show (3 : ℕ) ≠ 1 by decide),
      Formula.real_update fresh]
    exact c

theorem cap_eq {i : ℕ} (n : i ≠ 0) (d : i ≠ 1) : Capped (.eq 1 i) := by
  intro w σ a
  obtain ⟨z,r,h⟩ := pairing (a i) (a i)
  refine ⟨z,r,fun _ _ => ⟨_,(h _).mpr (.inl rfl),?_⟩⟩
  simp [Sat,Formula.Real,n,d]

theorem cap_member : Capped (bel 0 1) := by
  intro w σ a
  obtain ⟨z,r,h⟩ := pairing (a 2) (a 2)
  refine ⟨z,r,fun x m => ⟨_,(h _).mpr (.inl rfl),?_⟩⟩
  simp [Sat,bel,Formula.Real]; exact m

theorem cap_copy : Capped (.eq 1 0) := by
  intro w σ a
  exact ⟨_,a 2,fun x m => ⟨_,m,by simp [Sat,Formula.Real]⟩⟩

def singletonRequest := Schema.collect (.eq 1 4)
theorem singletonSource : Source.Base singletonRequest := .collect (.eq _ _) (by simp [Formula.free])

theorem trace_singleton (a : Ready w τ) : ¬Trace body o ρ L k w (tr τ true singletonRequest) :=
  trace_collect a (.eq _ _) (by simp [Formula.free]) (cap_eq (by decide) (by decide))

def single := (bel 0 1).and (every 4 1 (.eq 4 0))
theorem single_mat : Matrix true single := .both (.mem _ _) (every_small (by decide) (.eq _ _))
theorem single_fresh : ¬single.free false 3 := by simp [single,bel,every,bounded,Formula.free]
theorem single_source : Source.Base (Schema.collect single) := .collect single_mat single_fresh

theorem single_iff (σ : ℕ → Obj) (x y : Obj) : Sat (update (update σ 0 x) 1 y) single ↔
    ∀ t, member t y ↔ t = x := by
  simp (disch := decide) only [Sat,single,every_real,bel,Formula.Real,update_self,update_of_ne]
  exact ⟨fun ⟨a,h⟩ t => ⟨h t,fun e => e.symm ▸ a⟩,fun h => ⟨(h x).mpr rfl,fun t => (h t).mp⟩⟩

theorem single_gap (z : Obj) : ∃ i, ¬∃ y, member y z ∧ ∀ t, member t y ↔ t = num (i+1) := by
  by_contra! h
  choose y m g using h
  have inj : Injective y := by
    intro i j e
    have a := (g i _).mpr rfl
    rw [e] at a
    exact Nat.succ.inj (num_inj ((g j _).mp a))
  apply Set.infinite_range_of_injective inj
  apply (columns z).off.subset
  rintro _ ⟨i,rfl⟩
  refine ⟨m i,?_⟩
  rintro ⟨n,e⟩
  have t := g i; rw [← e] at t
  obtain ⟨_,lt,_⟩ := (num_mem _ _).mp ((t _).mpr rfl)
  have a := (t _).mp ((num_mem _ _).mpr ⟨0,by omega,rfl⟩)
  exact Nat.zero_ne_add_one _ (num_inj a)

theorem induction_source : Source.Base (Schema.foundation (.neg (.eq 0 2))) :=
  .induction (.neg (.eq _ _)) (by simp [Formula.free])

theorem induction_fails : ¬Sat (fun _ => atom 2) (Schema.foundation (.neg (.eq 0 2))) := by
  rw [Sat,Schema.foundation_real (.neg (.eq _ _)) (by simp [Formula.free])]
  simp only [Schema.Inducts,EdgeCode.Sat,Formula.Real,update_self,update_of_ne (by decide : (2 : ℕ) ≠ 0)]
  intro h; apply h _ _ rfl
  intro x; by_cases e : x = atom 2
  · subst x; exact fun h => (h _ ((loop_iff _).mpr rfl) rfl).elim
  exact fun _ => e

theorem single_fails : ¬Sat (fun _ => atom 0) (Schema.collect single) := by
  rw [Sat,Schema.collect_real single_mat single_fresh]
  intro h
  obtain ⟨z,c⟩ := h (fun x m => by
    refine ⟨code (false,{x}),(single_iff _ _ _).mpr ?_⟩
    simp [member])
  obtain ⟨i,b⟩ := single_gap z
  obtain ⟨y,r,t⟩ := c _ ((omega_iff _).mpr ⟨i+1,rfl⟩)
  exact b ⟨y,r,(single_iff _ _ _).mp t⟩

end R5KFairAxioms
