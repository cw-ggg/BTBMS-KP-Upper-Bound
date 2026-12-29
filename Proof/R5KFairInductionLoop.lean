import R5KFairAxioms

/-! A parameter-free induction instance and both paid signs of its translation. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairInduction
open R5KFairCompile Function R5KLogic R5KLowerGap R5KFairAxioms
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KLowerRestart.FairRun (X graph)
variable {w v : World} {o : OrderD} {ρ : Valuation} {k L i : ℕ} {τ : ℕ → Obj}
  {Q : Declared.Order} {F : Set Formula} {q : Formula} {x : Obj}

def predAll (q : Formula) := Formula.all 0 ((bel 0 1).imp q)
def atPoint (q : Formula) := Formula.ex 0 ((Formula.eq 0 1).and q)
def progress (q : Formula) := Formula.all 1 ((predAll q).imp (atPoint q))

theorem pred_tr (τ : ℕ → Obj) (s : Bool) (q : Formula) :
    tr τ s (predAll q) = tr τ s (every 0 1 q) := by
  cases s <;> rfl

theorem ready_update (a : Ready w τ) (j : ℕ) (r : Avail w x) : Ready w (update τ j x) := by
  intro l; by_cases e : l = j
  · simpa [e] using r
  rw [update_of_ne e]; exact a l

theorem map_lift (τ : ℕ → Obj) (f : X → X) (j : ℕ) :
    Option.map (shift f) ∘ lift τ j = lift (shift f ∘ τ) j := by
  funext l; by_cases h : l = j <;> simp [lift,h]

theorem moved (a : Ready w τ) {f : X → X} {n : ℕ} (r : Keep w v n f)
    (m : Matrix true q) (h : Sat τ q) : Sat (shift f ∘ τ) q := by
  have t : N.Holds rel τ (tr id true q) := by rw [tr_small_real m,comp_id]; exact h
  have u := carried a r (tr_small m _ _) t
  rwa [tr_small_real m,comp_id] at u

def irref := (bel 0 0).neg
def source := Schema.foundation irref

theorem mat : Matrix true irref := .neg (.mem _ _)
theorem fresh : ¬irref.free false 1 := by simp [irref,bel,Formula.free]
theorem legal : Source.Base source := .induction (HeadBackground.weaken mat) fresh
theorem depth : size source = 5 := rfl

theorem fails (τ : ℕ → Obj) : ¬Sat τ source := by
  rw [Sat,source,Schema.foundation_real (HeadBackground.weaken mat) fresh]
  simp only [Schema.Inducts,EdgeCode.Sat,irref,bel,Formula.Real,update_self]
  intro h
  exact h (fun u ih m => ih u m m) (atom 2) ((loop_iff _).mpr rfl)

/-- At a challenge to progress, self-membership defeats the premise.
Otherwise the old object itself is the required available witness. -/
theorem progress_ok (a : Ready w τ) : ¬Trace body o ρ L k w (tr τ true (progress irref)) := by
  cases k with
  | zero => simp [Trace]
  | succ k =>
    rw [progress,Formula.all,tr,tr,Bool.not_true,Trace]
    rintro ⟨v,f,x,t,r,h⟩
    rw [tr_map,map_lift,tr_inst] at h
    have b := ready_update (shift_ready a t.toKeep) 1 r
    cases k with
    | zero => simp [Trace] at h
    | succ k =>
      rw [tr,Bool.not_false,Formula.imp,tr,tr,Bool.not_true,Trace] at h
      by_cases e : R5KFairAxioms.member x x
      · obtain ⟨_,g,j,d⟩ := h _ (.inl rfl)
        rw [tr_map,pred_tr] at d
        refine plain (shift_ready b j.toKeep) (.neg (every_small (by decide) mat)) ?_ d
        rw [Sat,Formula.Real,every_real (by decide)]
        simp only [Formula.Real,irref,bel,comp_apply,update_self]
        have m := (stable j.toKeep r r).mpr e
        exact fun z => z _ m m
      obtain ⟨_,g,j,d⟩ := h _ (.inr rfl)
      rw [tr_map] at d
      refine exists_plain (shift_ready b j.toKeep) (.both (.eq _ _) mat) ?_ d
      exact ⟨_,available j.toKeep r,by
        simp only [Sat,Formula.Real,irref,bel,comp_apply,update_self,update_of_ne (by decide : (1 : ℕ) ≠ 0)]
        exact ⟨trivial,fun m => e ((stable j.toKeep r r).mp m)⟩⟩

theorem opposite (a : Ready w τ) : ¬Trace body o ρ L k w (tr τ false source) := by
  cases k with
  | zero => simp [Trace]
  | succ k =>
    rw [source,Schema.foundation,Formula.imp,tr,tr,Bool.not_false,Trace]
    rintro ⟨_,g,t,h|h⟩ <;> rw [tr_map] at h
    · exact progress_ok (shift_ready a t.toKeep) h
    refine exists_plain (shift_ready a t.toKeep) (Matrix.neg mat) ?_ h
    refine ⟨atom 2,?_,?_⟩
    · intro _ m; cases m
    simp only [Sat,irref,Formula.Real,bel,update_self]
    exact not_not.mpr ((loop_iff _).mpr rfl)

theorem negative (l : Lose o ρ w) (d : 5 ≤ L) (b : 6 ≤ k) (pay : Pay w (bank L (k+1))) :
    ∃ v f, Step o ρ w v L k f ∧ No body o ρ v (tr allZero true source) := by
  obtain ⟨v,g,t,s⟩ := decideN body l pay (A := tr allZero true source) d
  rw [tr_map,show shift g ∘ allZero = allZero from rfl] at s
  refine ⟨v,g,t,s.resolve_left ?_⟩
  intro h
  apply opposite (o := o) (ρ := ρ) (L := L) (k := k) (zero_ready v)
  rw [← show (tr id false source).map allZero = tr allZero false source from by rw [tr_map,comp_id]]
  apply track (tr id false source) t.lose t.paid d b (zero_ready v)
  rwa [tr_map,comp_id,No,tr_dual]

theorem paid (m : source ∈ F) (z : Core body o ρ Q i L w) (b : 6 ≤ k)
    (pay : Pay w (bank L (k+1))) :
    ∃ v f, Step o ρ w v L k f ∧ Core body o ρ Q i L v ∧ Pay v (bank L k) ∧
      Ready v allZero ∧ No body o ρ v (tr allZero true source) ∧
      Trace body o ρ L k v (tr allZero true source) ∧ Leaf F body o ρ v := by
  obtain ⟨v,f,t,h⟩ := negative z.lose z.len b pay
  exact ⟨v,f,t,z.move t,t.paid,zero_ready v,h,track_source (z.move t) t.paid z.len b (zero_ready v) h,
    .source _ m legal _ (zero_ready v) h⟩

theorem remainder (m : source ∈ F) (z : Core body o ρ Q i L w)
    (pay : Pay w (bank L (L+1+1))) : Remainder o Q F L := by
  obtain ⟨v,_,_,c,p,a,h,t,_⟩ := paid m z (Nat.succ_le_succ z.len) pay
  exact ⟨ρ,i,v,source,allZero,c,p,m,legal,.induction (HeadBackground.weaken mat) fresh
    (fun j => j.excluded a t),z.len,a,h,t⟩

theorem concrete (o : OrderD) : ∃ ρ v, Lose o ρ v ∧ Pay v (bank 5 6) ∧
    No body o ρ v (tr allZero true source) ∧ Trace body o ρ 5 6 v (tr allZero true source) := by
  obtain ⟨p,v,l,_,e⟩ := graph.pair (bank 5 7)
  let w : World := ⟨v,{p.val},by simpa using l,{0},bank 5 7⟩
  let ρ : Valuation := fun _ => Order.succ (Inc o v)
  have loss : Lose o ρ w := fun _ _ => Order.lt_succ _
  have pay : Pay w (bank 5 7) := ⟨_,Finset.mem_singleton_self _,e⟩
  obtain ⟨u,_,r,h⟩ := negative loss le_rfl le_rfl pay
  refine ⟨ρ,u,r.lose,r.paid,h,?_⟩
  exact trackTr r.lose r.paid (p := source) le_rfl (zero_ready u) h

end R5KFairInduction
