import OrdinalBridge.Refresh.Margin

/-! A schedule-defined sequence of genuine upper endpoints strictly below
name 6557. The formula uses the original stage width, with no search for
a favorable time and no need to evaluate the stage. -/
set_option autoImplicit false
namespace OrdinalBridge.Deeper.Revisit
open OmegaY.PTO OmegaY.Keys OneY.PairPTO Source.Schedule Ordinal
open FairSeed (diag diagonal_seed first_edge)
open scoped Ordinal
noncomputable section
variable {k j x n m : ℕ}

def ticket (k n : ℕ) := code 0 (code (Fair.number (diag k 2 6557)) (code 6557 (code 2 n)))

theorem right (i j : ℕ) : j ≤ code i j := by
  have large (n : ℕ) : n ≤ Source.Schedule.start n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => rw [Source.Schedule.start];omega
  exact (Nat.le_add_left _ _).trans ((large _).trans (Nat.le_add_right _ _))

theorem timed (k n : ℕ) : n < ticket k n := by
  have p : n < code 2 n := by
    have h : n ≤ code 0 (2+n) := (Nat.le_add_left _ _).trans (right ..)
    unfold code at *
    rw [Nat.zero_add,Nat.add_zero] at h
    exact h.trans_lt (Nat.lt_add_of_pos_right (by decide))
  exact p.trans_le ((right ..).trans ((right ..).trans (right ..)))

def time (k : ℕ) : ℕ → ℕ
  | 0 => ticket k 6556
  | i+1 => ticket k (time k i)

theorem increasing (k : ℕ) : StrictMono (time k) := strictMono_nat_of_lt_succ (fun i => timed k (time k i))

theorem request (k n : ℕ) :
    Source.schedule (time k n) = ⟨0,Fair.number (diag k 2 6557),6557,2⟩ := by
  have general (p c u m : ℕ) : Source.schedule (code 0 (code p (code c (code u m)))) = ⟨0,p,c,u⟩ := by
    simp only [Source.schedule,split_code]
  cases n with
  | zero => exact general _ 6557 2 6556
  | succ i => exact general _ 6557 2 (time k i)

theorem scheduled (h : 2 ≤ k) (n : ℕ) :
    (Fair.event (k+1) 0 (time k n)).i = 0 ∧ (Fair.event (k+1) 0 (time k n)).q = diag k 2 6557 ∧
      (Fair.event (k+1) 0 (time k n)).x = 6557 := by
  have l : 6556 ≤ time k n := (timed k 6556).le.trans ((increasing k).monotone (Nat.zero_le n))
  have u := Fair.persists l (born (by omega : 1 ≤ k))
  unfold Fair.event
  rw [request]
  rw [← Fair.unpack_number (diag k 2 6557)] at u
  unfold Fair.choose
  rw [dif_pos u]
  exact ⟨rfl,Fair.unpack_number _,rfl⟩

def name (k i : ℕ) := (Fair.atTime (k+1) 0 (time k i)).n

def rank (k i : ℕ) := typein (Fair.Lt (k+1) 0) (name k i)

theorem held (h : 2 ≤ k) (i : ℕ) : (Fair.atTime (k+1) 0 (time k i+1)).Held 0
    (diag k 3 (name k i)) (name k i) 6557 := by
  obtain ⟨l,q,a⟩ := scheduled h i
  have e : (Fair.event (k+1) 0 (time k i)).q = diag k 2 (Fair.event (k+1) 0 (time k i)).x := by rw [a,q]
  have r := birth _ l e h
  rw [a] at r
  exact r

theorem prior {s : Fair.Stage (k+1) 1} (d : s.Move) (h : s.Before x d.x) :
    d.result.Before x s.n := by
  have r := d.copied (x:=d.x) ⟨d.ok.1,d.ok.2.1,d.cu⟩
  have id : d.read d.x = s.n := by
    change (if s.pos d.x < s.pos d.x then d.x else s.n + (s.pos d.x-s.pos d.x)) = s.n
    simp
  rw [id] at r
  refine ⟨h.1.trans d.grows,r.1,?_⟩
  rw [d.position h.1,r.2,old,Fair.Stage.Move.c,if_pos h.2.2]
  exact h.2.2

theorem strict (h : 2 ≤ k) : StrictMono (rank k) := by
  intro i j ij
  have u := Fair.persists (Nat.succ_le_of_lt (increasing k ij)) (held h i)
  have v : (Fair.atTime (k+1) 0 (time k j)).Before (name k i) (Fair.event (k+1) 0 (time k j)).x := by
    rw [(scheduled h j).2.2]
    exact ⟨u.1,u.2.1,((Fair.atTime _ _ _).good.valid u.2.2.2).2.2.1⟩
  exact (typein_lt_typein _).mpr ⟨time k j+1,prior _ v⟩

private theorem gap_named {X : Type} [LinearOrder X] [WellFoundedLT X] [Countable X]
    (d : Fair.Naming (k+1) 0 X) (h : 2 ≤ k) (i : ℕ) :
    b (k+1) ≤ typein ((· < ·) : X → X → Prop) (d.name.symm (name k i)) ∧
      typein ((· < ·) : X → X → Prop) (d.name.symm (name k i)) <
        typein ((· < ·) : X → X → Prop) (d.name.symm 6557) ∧
      LocalStatic.Closed (typein ((· < ·) : X → X → Prop) (d.name.symm (name k i))) := by
  have e := edge d (held h i)
  have z := (d.witness.valid e).2.2
  have l := (d.witness.valid (edge d (born (by omega : 1 ≤ k)))).2.2
  have a : (Fair.atTime (k+1) 0 1).Held 0 (diag k 1 2) 2 0 := by
    have t : diag k 1 2 = axis k 2 := by
      funext j;cases j using Fin.cases <;> simp [diag,axis,headKey,high]
    rw [t];exact first_edge k 0
  have u : d.name.symm 2 < d.witness.p := (d.witness.valid (edge d a)).2.2
  exact ⟨diagonal_seed e (by simp [diag]) (z.trans (l.trans u)) ((l.trans u).trans d.witness.lt).le,
    (typein_lt_typein _).mpr z,LocalStatic.diagonal e (by simp [diag])⟩

theorem gap (h : 2 ≤ k) (i : ℕ) : b (k+1) ≤ rank k i ∧ rank k i < inner k ∧ LocalStatic.Closed (rank k i) := by
  let o := IsWellOrder.linearOrder (Fair.Lt (k+1) 0)
  let d : @Fair.Naming (k+1) 0 ℕ o := ⟨Equiv.refl _,fun _ _ => Iff.rfl⟩
  exact @gap_named k ℕ o ⟨Fair.wellFounded _ _⟩ inferInstance d h i

theorem third : b 3 ≤ rank 2 0 ∧ rank 2 0 < rank 2 1 ∧ rank 2 1 < inner 2 :=
  ⟨(gap le_rfl _).1,strict le_rfl (by decide : 0 < 1),(gap le_rfl _).2.1⟩

#print axioms right
#print axioms timed
#print axioms increasing
#print axioms request
#print axioms scheduled
#print axioms held
#print axioms prior
#print axioms strict
#print axioms gap
#print axioms third
end
end OrdinalBridge.Deeper.Revisit
