import R5KFairFamiliesCollect

/-! An obstruction specific to these columns, witnessed by pairs with ω
after a single paid decision. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairFamilies
open R5KFairCompile Function R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KLowerRestart.FairRun (X)
variable {w : World} {o : OrderD} {ρ : Valuation} {k L : ℕ}

def allZero : ℕ → Obj := fun _ => atom 0

theorem zero_ready (w : World) : Ready w allZero := by intro _ _ m; cases m

def withOmega := ((bel 0 1).and (bel 2 1)).and (every 4 1 ((Formula.eq 4 0).neg.imp (.eq 4 2)))

theorem double_mat : Matrix true withOmega := by
  exact .both (.both (.mem _ _) (.mem _ _)) (every_small (by decide)
    (.neg (.both (.neg (.eq _ _)) (.neg (.eq _ _)))))

theorem double_fresh : ¬withOmega.free false 3 := by
  simp [withOmega,bel,every,bounded,Formula.free,Formula.imp]

theorem double_source : Source.Base (Schema.collect withOmega) := .collect double_mat double_fresh

theorem double_iff (σ : ℕ → Obj) (x y : Obj) : Sat (update (update σ 0 x) 1 y) withOmega ↔
    Graph.Double rel y x (σ 2) := by
  simp (disch := decide) only [Sat,withOmega,every_real,bel,Formula.real_imp,Formula.Real,
    update_self,update_of_ne,Graph.Double,OmegaY.PTO.Gap.Reduct.Mem,rel]
  constructor
  · rintro ⟨⟨a,b⟩,h⟩ t
    refine ⟨fun m => or_iff_not_imp_left.mpr (h t m),?_⟩
    rintro (rfl|rfl) <;> assumption
  exact fun h => ⟨⟨(h x).mpr (.inl rfl),(h _).mpr (.inr rfl)⟩,fun t m ne => ((h t).mp m).resolve_left ne⟩

theorem double_gap (z : Obj) : ∃ i, ¬∃ y, member y z ∧ Graph.Double rel y (num i) (atom 0) := by
  by_contra! h
  choose y m g using h
  have inj : Injective y := by
    intro i j e
    have a := (g i _).mpr (.inl rfl)
    rw [e] at a
    exact num_inj (((g j _).mp a).resolve_right (fun t => omega_out ⟨i,t⟩))
  apply Set.infinite_range_of_injective inj
  apply (off z).subset
  rintro _ ⟨i,rfl⟩
  refine ⟨m i,?_⟩
  rintro ⟨k,n,e⟩
  have a := g i; rw [← e] at a
  have b := (a _).mpr (.inr rfl)
  cases k with
  | zero =>
    obtain ⟨j,_,r⟩ := (num_mem _ (n+1)).mp b; exact omega_out ⟨j,r⟩
  | succ k =>
    have d := (a _).mpr (.inl rfl)
    exact omega_out ⟨i,((one_mem _ _).mp d).trans ((one_mem _ _).mp b).symm⟩

theorem double_yes (x : Obj) (a : Avail w x) :
    ¬Trace body o ρ L k w (tr (update allZero 0 x) true (.ex 1 withOmega)) := by
  apply exists_plain _ double_mat
  · obtain ⟨z,r,h⟩ := pairing a (zero_ready w 2)
    exact ⟨z,r,(double_iff _ _ _).mpr h⟩
  intro i; by_cases h : i = 0
  · simpa [h] using a
  rw [update_of_ne h]; exact zero_ready w i

theorem double_left : ¬Trace body o ρ L k w (tr allZero true
    (.all 0 ((bel 0 2).imp (.ex 1 withOmega)))) := by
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
        ((bel 0 2).imp (.ex 1 withOmega))) at h
      rw [Formula.imp,tr,tr,Bool.not_true,Trace] at h
      obtain ⟨u,j,r,d⟩ := h _ (.inr rfl)
      rw [tr_map,comp_update,show shift j ∘ allZero = allZero from rfl] at d
      exact double_yes _ (available r.toKeep a) d

theorem double_right : ¬Trace body o ρ L k w (tr allZero false
    (.ex 3 (.all 0 ((bel 0 2).imp (bounded 1 3 withOmega))))) := by
  cases k with
  | zero => simp [Trace]
  | succ k =>
    rw [tr,Trace]
    rintro ⟨v,g,z,t,a,h⟩
    rw [tr_map,← show lift allZero 3 = Option.map (shift g) ∘ lift allZero 3 from by
      funext i; by_cases e : i = 3 <;> simp [lift,e,allZero],tr_inst] at h
    have mat := Matrix.neg (every_small (by decide : (0 : ℕ) ≠ 2)
      (Matrix.bd 1 3 (by decide) double_mat))
    apply plain (o := o) (ρ := ρ) (L := L) (k := k) (τ := update allZero 3 z) (w := v) _ mat _ h
    · intro i; by_cases e : i = 3
      · simpa [e] using a
      rw [update_of_ne e]; exact zero_ready v i
    · simp (disch := decide) only [Sat,Formula.Real,every_real,bounded,bel,update_self,update_of_ne,
        update_comm (show (3 : ℕ) ≠ 0 by decide),update_comm (show (3 : ℕ) ≠ 1 by decide),
        Formula.real_update double_fresh]
      obtain ⟨i,b⟩ := double_gap z
      intro c
      obtain ⟨y,r,p⟩ := c _ ((omega_iff _).mpr ⟨i,rfl⟩)
      exact b ⟨y,r,(double_iff _ _ _).mp p⟩

theorem double_trace_gap : ¬Trace body o ρ L k w (tr allZero false (Schema.collect withOmega)) := by
  cases k with
  | zero => simp [Trace]
  | succ k =>
    rw [Schema.collect,Formula.imp,tr,tr,Bool.not_false,Trace]
    rintro ⟨_,g,_,h|h⟩ <;> rw [tr_map,show shift g ∘ allZero = allZero from rfl] at h
    · exact double_left h
    exact double_right h

theorem double_size : size (Schema.collect withOmega) = 10 := rfl

theorem double_negative (l : Lose o ρ w) (d : 10 ≤ L) (b : 11 ≤ k) (pay : Pay w (bank L (k+1))) :
    ∃ v f, Step o ρ w v L k f ∧ No body o ρ v (tr allZero true (Schema.collect withOmega)) := by
  let p := Schema.collect withOmega
  obtain ⟨v,g,t,s⟩ := decideN body l pay (A := tr allZero true p) d
  rw [tr_map,show shift g ∘ allZero = allZero from rfl] at s
  refine ⟨v,g,t,s.resolve_left ?_⟩
  intro h
  apply double_trace_gap (w := v) (o := o) (ρ := ρ) (L := L) (k := k)
  rw [← show (tr id false p).map allZero = tr allZero false (Schema.collect withOmega) from by
    rw [tr_map,comp_id]]
  apply track (tr id false p) t.lose t.paid d b (zero_ready v)
  rwa [tr_map,comp_id,No,tr_dual]

variable {Q : Declared.Order} {F : Set Formula} {i : ℕ}

theorem double_exit (m : Schema.collect withOmega ∈ F) (z : Core body o ρ Q i L w)
    (d : 10 ≤ L) (b : 11 ≤ k) (pay : Pay w (bank L (k+1))) :
    ∃ v, Core body o ρ Q i L v ∧ Pay v (bank L k) ∧ Leaf F body o ρ v := by
  obtain ⟨v,_,t,h⟩ := double_negative z.lose d b pay
  exact ⟨v,z.move t,t.paid,.source _ m double_source _ (zero_ready v) h⟩

end R5KFairFamilies
