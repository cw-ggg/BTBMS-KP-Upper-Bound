import R5KFairSpanSlice

/-! Iterate the transferred test in the original registered game. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairSpan
open R5KLowerGap R5KFairCompile R5KFairAudit R5KWorlds R5KLogic
open R5KLowerRestart.FairRun (graph)
open R5KFairLevels (O)
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic Ordinal
variable {Q P : Declared.Order} {i j n k : ℕ} {o : OrderD} {ρ : Valuation}
  {S : List ℕ} {B : Body} {α d : O}

theorem Gain.many (h : Gain o n α) (e : Earn B o ρ Q S d) (k : ℕ) :
    Earn B o ρ Q (List.replicate k n ++ S) (d + α * (k : O)) := by
  induction k with
  | zero => simpa using e
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,castNext,Ordinal.mul_succ,← add_assoc]
    exact h.add ih

theorem Gain.raise (h : Gain o n α) (pos : 0 < α) : Gain o (n+1) (α * omega0) := by
  have cap := h.cap
  refine ⟨by omega,?_⟩
  intro B ρ Q S d e i bad
  apply le_of_not_gt
  intro l
  obtain ⟨r,m,z⟩ := (((isNormal_add_right d).comp (isNormal_mul_right pos)).lt_iff_exists_lt
    isSuccLimit_omega0).mp l
  obtain ⟨k,rfl⟩ := lt_omega0.mp m
  exact z.not_ge (h.many e k i (bad.extend (by omega) (by omega) k))

theorem Gain.iter (h : Gain o n α) (pos : 0 < α) (k : ℕ) :
    Gain o (n+k) (α * omega0 ^ (k : O)) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [castNext,opow_succ,← mul_assoc]
    exact ih.raise (mul_pos pos (opow_pos _ omega0_pos))

theorem Gain.floor (h : Gain o n α) : Floor o n α := by
  intro Q i a
  obtain ⟨ρ,w,c,x,m,e⟩ := a
  let v := { w with L := max w.L n }
  have keep : Keep w v n id :=
    ⟨⟨fun r => r.1,fun _ _ l => l,fun _ => le_rfl,Finset.Subset.refl _,le_max_left ..,
      fun _ _ _ u => u⟩,fun _ _ _ u => u⟩
  have cap := h.cap
  have bad : Bad emptyB o ρ Q i [n] :=
    ⟨v,⟨c.lose,c.len,H.carry c.num keep (show 1 < n by omega),H.carry c.bad keep
      (show 11 < n by omega)⟩,x,whole (w:=v) m,le_max_right ..,e,trivial⟩
  have low : Earn emptyB o ρ Q [] 0 := fun _ _ => bot_le
  simpa using h.add low i bad

theorem Floor.script (h : Floor o n α) (l : Q.full.otp ≤ α) : graph.Script o Q := by
  letI := Q.full.wo
  exact close (n:=n) fun i a => (typein_lt_type Q.full.lt i).not_ge (l.trans (h a))

theorem Gain.one (o : OrderD) : Gain o 15 1 := by
  refine ⟨le_rfl,?_⟩
  intro B ρ Q S d e i a
  letI := Q.full.wo
  obtain ⟨y,l,t⟩ := descend (a.extend (by decide) (show 14 < 15 by decide) 7)
  exact Order.succ_le_iff.mpr ((e y t).trans_lt ((typein_lt_typein _).mpr l))

theorem CheckPoint.gain (h : CheckPoint o n α) : Gain o (max n 15 + 2) (Order.succ α) := by
  obtain ⟨P,j,_,d,_,_,_,_,ht,cut,len,pay,l,no⟩ := h
  letI := P.full.wo
  have f := Floor.of_no ((tested d ht cut len pay).not.mp no)
  have floor : Floor o (max n 15) (Order.succ α) := fun _ _ a =>
    (Order.succ_le_succ l).trans (f (a.lower (le_max_left ..)))
  exact floor.gain (le_max_right ..) (Order.succ_le_iff.mpr (l.trans_lt (typein_lt_type P.full.lt j)))

/-- Every successful test, even on another program, has a whole interval
of consequences. The finite multiplier exponent is chosen for this Q. -/
theorem CheckPoint.amplify (h : CheckPoint o n α)
    (l : Q.full.otp < Order.succ α * omega0 ^ omega0) : graph.Script o Q := by
  have pos : 0 < Order.succ α := bot_le.trans_lt (Order.lt_succ _)
  have norm := (isNormal_mul_right pos).comp (isNormal_opow one_lt_omega0)
  obtain ⟨r,k,lt⟩ := (norm.lt_iff_exists_lt isSuccLimit_omega0).mp l
  obtain ⟨t,rfl⟩ := lt_omega0.mp k
  exact (h.gain.iter pos t).floor.script lt.le

theorem uniform (h : ∀ i, ∃ α, CheckPoint o n α ∧ rank Q i < Order.succ α * omega0 ^ (k : O)) :
    graph.Script o Q := by
  apply close (n:=max n 15 + 2 + k)
  intro i a
  obtain ⟨α,p,l⟩ := h i
  exact l.not_ge ((p.gain.iter (bot_le.trans_lt (Order.lt_succ _)) k).floor a)

#print axioms CheckPoint.amplify
#print axioms uniform
end R5KFairSpan
