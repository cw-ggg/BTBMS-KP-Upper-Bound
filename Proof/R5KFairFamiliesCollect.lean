import R5KFairFamiliesTrace

/-! Collection with moving parameters and exact singleton images. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairFamilies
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

theorem cap_single : Capped single := by
  intro w σ a
  obtain ⟨z,r,h⟩ := single_family (a 2)
  exact ⟨z,r,fun x m => ⟨one x,(h _).mpr ⟨x,m,rfl⟩,(single_iff _ _ _).mpr (one_mem x)⟩⟩

theorem trace_single (a : Ready w τ) : ¬Trace body o ρ L k w (tr τ true (Schema.collect single)) :=
  trace_collect a single_mat single_fresh cap_single

theorem all_numbers (w : World) : ∃ z, Avail w z ∧ ∀ y, member y z ↔ ∃ i, y = one (num i) := by
  obtain ⟨z,r,h⟩ := single_family (w := w) (a := atom 0) (fun _ m => by cases m)
  refine ⟨z,r,fun y => (h _).trans ⟨?_,?_⟩⟩
  · rintro ⟨x,m,rfl⟩; obtain ⟨i,rfl⟩ := (omega_iff _).mp m; exact ⟨_,rfl⟩
  rintro ⟨i,rfl⟩; exact ⟨_,(omega_iff _).mpr ⟨i,rfl⟩,rfl⟩

theorem one_shift (a : Avail w t) {q : ℕ} (j : Keep w v q f) :
    shift f (one t) = one (shift f t) := by
  apply row_inj
  rw [transport j (one_avail a)]
  simp [one,moveRow,rename,shift]

theorem movable_family (a : Avail w t) : ∃ z, Avail w z ∧ ∀ u g q, Keep w u q g →
    ∀ y, body u (H body o ρ u) y (shift g z) ↔ ∃ x, member x (shift g t) ∧ one x = y := by
  obtain ⟨z,r,h⟩ := single_family a
  refine ⟨z,r,fun _ g _ j y => ⟨fun m => ?_,?_⟩⟩
  · obtain ⟨b,k,rfl⟩ := back j r m
    obtain ⟨x,e,rfl⟩ := (h b).mp k
    exact ⟨_,(stable j (down a e) a).mpr e,(one_shift (down a e) j).symm⟩
  rintro ⟨x,m,rfl⟩
  obtain ⟨b,k,rfl⟩ := back j a m
  rw [← one_shift (down a k) j]
  exact (stable j (one_avail (down a k)) r).mpr ((h _).mpr ⟨_,k,rfl⟩)

theorem single_size : size (Schema.collect single) = 9 := rfl

theorem single_closed (l : Lose o ρ w) (pay : Pay w (bank L k)) (d : 9 ≤ L) (b : 10 ≤ k)
    (a : Ready w τ) : ¬No body o ρ w (tr τ true (Schema.collect single)) := by
  intro h
  apply trace_single (o := o) (ρ := ρ) (L := L) (k := k) a
  have e : (tr id true (Schema.collect single)).map τ = tr τ true (Schema.collect single) := by
    rw [tr_map,comp_id]
  rw [← e] at h ⊢
  exact track _ l pay d b a h

theorem single_positive (l : Lose o ρ w) (d : 9 ≤ L) (b : 10 ≤ k) (pay : Pay w (bank L (k+1)))
    (a : Ready w τ) : ∃ v g, Step o ρ w v L k g ∧
    Yes body o ρ v (tr (shift g ∘ τ) true (Schema.collect single)) := by
  obtain ⟨v,g,t,h⟩ := decideN body l pay (A := tr τ true (Schema.collect single)) (by
    have e : (tr id true (Schema.collect single)).map τ = tr τ true (Schema.collect single) := by
      rw [tr_map,comp_id]
    rw [← e,N.depth_map]; exact d)
  rw [tr_map] at h
  exact ⟨v,g,t,h.resolve_right (single_closed t.lose t.paid d b (shift_ready a t.toKeep))⟩

end R5KFairFamilies
