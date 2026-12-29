import OrdinalBridge.Cap.Ladder

/-! The supremum of all branches at the starred address remains below the model type. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Nested
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open Forest (attach After join_eq tail_step)
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j t u a b h : ℕ} {C : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ}
variable {m P o F H : Key} {d c e i : ℕ}
open Marked
theorem static_Q {Y : Type} {R' : Y → Y → Prop} [w : IsWellOrder Y R']
    [IsWellOrder ℕ L] (W : Static L R') (ha : ω+(R four+1)+1 < type L) :
    R Q < type R' := by
  letI o := IsWellOrder.linearOrder R'
  letI wf : WellFoundedLT Y := ⟨w.wf⟩
  obtain ⟨m,hm⟩ := typein_surj L ha
  have hi : ω+(R four+1) < typein L m := (Order.lt_succ _).trans_eq hm.symm
  obtain ⟨j,hj⟩ := typein_surj L (hi.trans (typein_lt_type _ _))
  have jm := (typein_lt_typein L).mp (hj.trans_lt hi)
  have small (n : ℕ) : (n : Ordinal.{0}) < typein L j :=
    (natCast_lt_omega0 n).trans_le (le_self_add.trans_eq hj.symm)
  choose i eq using fun n => typein_surj L ((small n).trans (typein_lt_type _ _))
  let I : Beyond.Levels L := ⟨i,fun n => (typein_lt_typein L).mp (by rw [eq,eq];simp)⟩
  let ρ (N : ℕ) := i (3+N)
  have scale : Scale L (i 3) ρ := by
    refine ⟨rfl,?_⟩
    intro a b ab
    apply (typein_lt_typein L).mp
    unfold ρ
    rw [eq,eq];exact Nat.cast_lt.mpr (by omega)
  have below (N : ℕ) : L (ρ N) j := (typein_lt_typein L).mp ((eq _).trans_lt (small _))
  have h : R four ≤ typein L j := (Order.lt_succ _).le.trans (le_add_self.trans_eq hj.symm)
  rw [rank_Q]
  refine lt_of_le_of_lt (Ordinal.iSup_le_iff.mpr ?_) (typein_lt_type R' W.E)
  intro N
  obtain ⟨o,t,s⟩ := prepare (I.lt 2) scale below jm h W (N+1)
  have p := path.next (N+2) ((sound030.ofPath path).always _)
  rw [branches] at p
  exact s.bound p (pay_fn I 0) (I.lt 2) scale below
theorem Q_stage : ∃ n, R Q < Tower.rank (n+1) := by
  have l : R four < type Before := YNext.one.trans_lt strict_bounds.1
  have o := one_lt_omega0.trans Tower.omega_lt
  have h := delta_add (delta_add Tower.omega_lt (delta_add (l.trans_eq native_delta) o)) o
  obtain ⟨n,hn⟩ := Tower.exists_gt h
  letI : IsWellOrder ℕ (Fair.Lt (Tower.rel n)) := Tower.wo (n+1)
  exact ⟨n,static_Q (Fair.witness (Tower.rel n)) hn⟩

theorem Q_lt : R Q < type Before := by
  obtain ⟨n,h⟩ := Q_stage
  exact (h.trans (Tower.below (n+1))).trans_eq native_delta.symm

set_option maxRecDepth 16384 in
theorem literal_Q : R (fromLimit 0 [2,1,1,1,1,1,1,1,2,2]) < type Before := Q_lt

#print axioms static_Q
#print axioms Q_stage
#print axioms Q_lt
#print axioms literal_Q
end
end OrdinalBridge.TbmsLower.Higher.Multi.Nested
