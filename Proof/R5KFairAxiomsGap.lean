import R5KFairAxiomsCollect

/-! The collection of singletons actually leaves a negative source leaf
after a single paid decision. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairAxioms
open R5KFairCompile Function R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KLowerRestart.FairRun (X)
variable {w : World} {o : OrderD} {ρ : Valuation} {k L : ℕ}

def allZero : ℕ → Obj := fun _ => atom 0

theorem zero_ready (w : World) : Ready w allZero := by intro _ _ m; cases m

theorem single_yes (x : Obj) (a : Avail w x) :
    ¬Trace body o ρ L k w (tr (update allZero 0 x) true (.ex 1 single)) := by
  apply exists_plain _ single_mat
  · obtain ⟨z,r,h⟩ := pairing a a
    exact ⟨z,r,(single_iff _ _ _).mpr (fun y => (h y).trans or_self_iff)⟩
  intro i; by_cases h : i = 0
  · simpa [h] using a
  rw [update_of_ne h]; exact zero_ready w i

theorem single_left : ¬Trace body o ρ L k w (tr allZero true
    (.all 0 ((bel 0 2).imp (.ex 1 single)))) := by
  cases k with
  | zero => simp [Trace]
  | succ k =>
    rw [Formula.all,tr,tr,Bool.not_true,Trace]
    rintro ⟨v,g,x,t,a,h⟩
    rw [tr_map,← show lift allZero 0 = Option.map (shift g) ∘ lift allZero 0 from by
      funext i; by_cases e : i = 0 <;> simp [lift,e,allZero],tr_inst] at h
    cases k with
    | zero => simp [Trace] at h
    | succ k =>
      change Trace body o ρ L (k+1) v (tr (update allZero 0 x) true
        ((bel 0 2).imp (.ex 1 single))) at h
      rw [Formula.imp,tr,tr,Bool.not_true,Trace] at h
      obtain ⟨u,j,r,d⟩ := h _ (.inr rfl)
      rw [tr_map,comp_update,show shift j ∘ allZero = allZero from rfl] at d
      exact single_yes _ (available r.toKeep a) d

theorem single_right : ¬Trace body o ρ L k w (tr allZero false
    (.ex 3 (.all 0 ((bel 0 2).imp (bounded 1 3 single))))) := by
  cases k with
  | zero => simp [Trace]
  | succ k =>
    rw [tr,Trace]
    rintro ⟨v,g,z,t,a,h⟩
    rw [tr_map,← show lift allZero 3 = Option.map (shift g) ∘ lift allZero 3 from by
      funext i; by_cases e : i = 3 <;> simp [lift,e,allZero],tr_inst] at h
    have mat := Matrix.neg (every_small (by decide : (0 : ℕ) ≠ 2)
      (Matrix.bd 1 3 (by decide) single_mat))
    apply plain (o := o) (ρ := ρ) (L := L) (k := k) (τ := update allZero 3 z) (w := v) _ mat _ h
    · intro i; by_cases e : i = 3
      · simpa [e] using a
      rw [update_of_ne e]; exact zero_ready v i
    · simp (disch := decide) only [Sat,Formula.Real,every_real,bounded,bel,update_self,update_of_ne,
        update_comm (show (3 : ℕ) ≠ 0 by decide),update_comm (show (3 : ℕ) ≠ 1 by decide),
        Formula.real_update single_fresh]
      obtain ⟨i,b⟩ := single_gap z
      intro c
      obtain ⟨y,r,p⟩ := c _ ((omega_iff _).mpr ⟨i+1,rfl⟩)
      exact b ⟨y,r,(single_iff _ _ _).mp p⟩

theorem trace_gap : ¬Trace body o ρ L k w (tr allZero false (Schema.collect single)) := by
  cases k with
  | zero => simp [Trace]
  | succ k =>
    rw [Schema.collect,Formula.imp,tr,tr,Bool.not_false,Trace]
    rintro ⟨_,g,_,h|h⟩ <;> rw [tr_map,show shift g ∘ allZero = allZero from rfl] at h
    · exact single_left h
    exact single_right h

theorem gap_size : size (Schema.collect single) = 9 := rfl

theorem single_negative (l : Lose o ρ w) (d : 9 ≤ L) (b : 10 ≤ k) (pay : Pay w (bank L (k+1))) :
    ∃ v f, Step o ρ w v L k f ∧ No body o ρ v (tr allZero true (Schema.collect single)) := by
  let p := Schema.collect single
  obtain ⟨v,g,t,s⟩ := decideN body l pay (A := tr allZero true p) d
  rw [tr_map,show shift g ∘ allZero = allZero from rfl] at s
  refine ⟨v,g,t,s.resolve_left ?_⟩
  intro h
  apply trace_gap (w := v) (o := o) (ρ := ρ) (L := L) (k := k)
  rw [← show (tr id false p).map allZero = tr allZero false (Schema.collect single) from by
    rw [tr_map,comp_id]]
  apply track (tr id false p) t.lose t.paid d b (zero_ready v)
  rwa [tr_map,comp_id,No,tr_dual]

variable {Q : Declared.Order} {F : Set Formula} {i : ℕ}

theorem gap_exit (m : Schema.collect single ∈ F) (z : Core body o ρ Q i L w)
    (d : 9 ≤ L) (b : 10 ≤ k) (pay : Pay w (bank L (k+1))) :
    ∃ v, Core body o ρ Q i L v ∧ Pay v (bank L k) ∧ Leaf F body o ρ v := by
  obtain ⟨v,_,t,h⟩ := single_negative z.lose d b pay
  exact ⟨v,z.move t,t.paid,.source _ m single_source _ (zero_ready v) h⟩

end R5KFairAxioms
