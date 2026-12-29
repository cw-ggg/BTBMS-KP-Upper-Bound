import R5KFairCompile

/-! Trace can return to its own endpoint. Real contracts only inspect
membership at strictly earlier endpoints. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairAudit
open R5KLowerGap R5KFairCompile R5KLogic R5KWorlds
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic
open OmegaY.PTO.Gap.Thin OneY.PairPTO OneY.PairPTO.ACA
open Val.Bounded
variable {B C : Body} {o : OrderD} {ρ : Valuation} {w : World} {L k : ℕ}

theorem below (h : ∀ v : World, v.d < w.d → B v = C v) : H B o ρ w = H C o ρ w := by
  induction w using (o.wf.onFun (f := World.d)).induction with
  | h w ih =>
    funext t
    apply propext
    rw [holds,holds]
    apply exists_congr; intro x
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    refine forall_congr' fun v => forall_congr' fun f => forall_congr' fun j => ?_
    rw [ih v j.lt (fun u l => h u (l.trans j.lt))]
    simp only [duty.eq_def,h v j.lt]

theorem independent (B C : Body) (o : OrderD) (ρ : Valuation) (w : World) (s : Bool) (a : NumF) :
    H B o ρ w (.num s a) ↔ H C o ρ w (.num s a) := by
  induction w using (o.wf.onFun (f := World.d)).induction generalizing s a with
  | h w ih =>
    rw [holds,holds]
    apply exists_congr; intro x
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    refine forall_congr' fun v => forall_congr' fun f => forall_congr' fun j => ?_
    have e := ih v j.lt
    cases s <;> cases a <;> simp [R5KFairCompile.move,duty.eq_def,positive,R5KFairCompile.flip,e]

theorem switch {Q : Declared.Order} {i : ℕ} (C : Body) (z : Core B o ρ Q i L w) :
    Core C o ρ Q i L w := ⟨z.lose,z.len,(independent ..).mp z.num,(independent ..).mp z.bad⟩

def emptyB : Body := fun _ _ _ _ => False
def here (w : World) : Body := fun v _ _ _ => v.d = w.d

def sepFalse : Formula := .ex 2 (Source.sep (.neg (.eq 0 0)))

theorem base : Source.Base sepFalse :=
  .separate (.neg (.eq _ _)) (by simp [Formula.free])

theorem stay (w : World) (q : ℕ) : Keep w w q id :=
  ⟨⟨fun h => h.1,fun _ _ h => h,fun _ => le_rfl,Finset.Subset.refl _,le_rfl,
    fun _ _ _ e => e⟩,fun _ _ _ e => e⟩

theorem fake (l : Lose o ρ w) (p : Pay w (bank L (k+6))) (τ : ℕ → Obj) :
    Trace (here w) o ρ L (k+6) w (tr τ true sepFalse) := by
  have s (j : ℕ) (h : j ≤ k+6) : Step o ρ w w L j id :=
    ⟨stay ..,l,p.lower (by unfold bank; omega)⟩
  rw [sepFalse,tr,Trace]
  intro x _
  refine ⟨w,id,s _ (by omega),?_⟩
  rw [shift_id,map_id,tr_inst,Source.sep,tr,Trace]
  refine ⟨w,id,s _ (by omega),.inl ?_⟩
  rw [shift_id,map_id,every,tr,Thin.bounded,tr,Bool.not_true,Trace]
  refine ⟨w,id,atom 0,s _ (by omega),by simp [Avail,atom],?_⟩
  rw [shift_id,Option.map_id,map_id,tr_inst,tr,Trace]
  intro Z alt
  refine ⟨w,id,s _ (by omega),?_⟩
  rw [shift_id,map_id]
  rcases alt with rfl|rfl
  · exact ⟨w,id,stay ..,rfl,l,rfl⟩
  rw [tr,Bool.not_false,tr,Trace]
  refine ⟨w,id,s _ (by omega),.inr ?_⟩
  rw [shift_id,map_id,tr,Bool.not_true,tr,Trace]

theorem noEmptyGuard {P : N (Option Obj)} {a b : Option Obj} :
    ¬Trace emptyB o ρ L (k+3) w (.quant false (.bin false (.atom false false a b) P)) := by
  intro t
  obtain ⟨v,f,x,_,_,z⟩ := t
  simp only [N.map,N.inst] at z
  rw [Trace] at z
  obtain ⟨_,_,_,j⟩ := z _ (.inl rfl)
  rw [N.map,Trace] at j
  obtain ⟨_,_,_,_,_,h⟩ := j
  exact h

theorem impossible (τ : ℕ → Obj) : ¬Trace emptyB o ρ L (k+5) w (tr τ true sepFalse) := by
  intro h
  rw [sepFalse,tr,Trace] at h
  obtain ⟨_,_,_,z⟩ := h (atom 0) (by simp [Avail,atom])
  rw [tr_inst,Source.sep,tr,N.map,Trace] at z
  obtain ⟨_,_,_,a|a⟩ := z <;>
    simp only [every,Thin.bounded,bel,tr,N.map,Bool.not_true] at a <;>
    exact noEmptyGuard a

theorem strict (l : Lose o ρ w) (p : Pay w (bank L (L+1))) (len : 5 ≤ L)
    (τ : ℕ → Obj) (a : ∀ j, Avail w (τ j)) :
    Trace (here w) o ρ L (L+1) w (tr τ true sepFalse) ∧
    ¬No (here w) o ρ w (tr τ true sepFalse) := by
  have s : size sepFalse ≤ L := by exact le_trans (by decide : size sepFalse ≤ 5) len
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le len
  rw [Nat.add_comm 5 k] at s p ⊢
  constructor
  · exact fake l p τ
  intro n
  have e : H (here w) o ρ w = H emptyB o ρ w := by
    apply below
    intro v d
    funext _ _ _
    exact propext (iff_false_intro d.ne)
  rw [No,Yes,e] at n
  exact impossible (k := k+1) τ (trackTr l p s a n)

theorem actual (o : OrderD) (ρ : Valuation) (L : ℕ) (len : 5 ≤ L) :
    ∃ (w : World) (B : Body), Lose o ρ w ∧ Pay w (bank L (L+1)) ∧
      ∀ τ : ℕ → Obj, (∀ j, Avail w (τ j)) →
        Trace B o ρ L (L+1) w (tr τ true sepFalse) ∧ ¬No B o ρ w (tr τ true sepFalse) := by
  obtain ⟨p,d,lt,_,e⟩ := R5KLowerRestart.FairRun.graph.pair (bank L (L+1))
  let w : World := ⟨d,{p.val},by simpa using (show p.val < d.val from lt),∅,bank L (L+1)⟩
  have l : Lose o ρ w := by simp [Lose,w]
  have a : Pay w (bank L (L+1)) := ⟨_,Finset.mem_singleton_self _,e⟩
  exact ⟨w,here w,l,a,strict l a len⟩

theorem surplus {Q : Declared.Order} {i : ℕ} {F : Set Formula}
    (z : Core B o ρ Q i L w) (p : Pay w (bank L (L+1))) (m : sepFalse ∈ F) :
    ∃ A, Core (here w) o ρ Q i L w ∧ Origin Q F w A ∧ Trace (here w) o ρ L (L+1) w A ∧
      ¬No (here w) o ρ w A ∧ Atomic (here w) o Q F L := by
  have a : ∀ _ : ℕ, Avail w (atom 0) := by simp [Avail,atom]
  have c := switch (here w) z
  have j := Origin.source (Q := Q) sepFalse m base (fun _ => atom 0) a
  obtain ⟨t,n⟩ := strict z.lose p z.len (fun _ => atom 0) a
  exact ⟨_,c,j,t,n,ρ,i,w,_,c,p,j,t⟩

/-- Separate exclusions of opposite membership literals do not combine. -/
theorem notUniform (l : Lose o ρ w) (p : Pay w (bank L k)) (x y : Obj) :
    (∀ s : Bool, ∃ B : Body, ¬Trace B o ρ L (k+1) w (.atom s false x y)) ∧
    ¬∃ B : Body, ∀ s : Bool, ¬Trace B o ρ L (k+1) w (.atom s false x y) := by
  constructor
  · intro s
    cases s
    · refine ⟨emptyB,?_⟩
      rintro ⟨_,_,_,_,_,h⟩
      exact h
    refine ⟨fun _ _ _ _ => True,?_⟩
    rintro ⟨_,_,_,h⟩
    exact h trivial
  rintro ⟨B,h⟩
  by_cases e : B w (H B o ρ w) (shift id x) (shift id y)
  · exact h false ⟨w,id,stay ..,rfl,l,e⟩
  exact h true ⟨w,id,⟨stay ..,l,p⟩,e⟩
end R5KFairAudit
