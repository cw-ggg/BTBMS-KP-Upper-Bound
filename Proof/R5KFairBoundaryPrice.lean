import R5KFairBoundaryCut

/-! A threshold for both games at the same price. The witnesses for the
two conjuncts are quantified separately. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairBoundary
open R5KLowerGap R5KWorlds R5KFairCheckpoint Ordinal OmegaY.PTO.Gap
open R5KFairLevels (O)
open R5KFairCompile (OrderD)
open R5KFairSpan (Charged)
open R5KLowerRestart.FairRun (graph)
variable {o : OrderD} {P Q : Declared.Order} {i n : ℕ} {α β : O}

def PairAt (o : OrderD) (n : ℕ) (P : Declared.Order) (i : ℕ) :=
  Charge o n P i ∧ Charged o n P i

def Lasts (o : OrderD) (P : Declared.Order) := ∀ n, ∃ i, PairAt o n P i

theorem PairAt.lower {k : ℕ} (c : PairAt o n P i) (l : k ≤ n) : PairAt o k P i :=
  ⟨c.1.lower l,c.2.lower l⟩

theorem PairAt.above {j : ℕ} (c : PairAt o n P i) (l : rank P i ≤ rank Q j) : PairAt o n Q j :=
  ⟨c.1.above l,c.2.above l⟩

def Floor (o : OrderD) (n : ℕ) (α : O) := ∀ ⦃P i⦄, Charge o n P i → α ≤ rank P i

open R5KFairLevels in
theorem gain (a : Floor o n α) (cap : 15 ≤ n) (host : α ≤ P.full.otp) :
    Force (J (n+2)) α := by
  refine ⟨rung (by omega),?_⟩
  intro B o' ρ Q S d earn i bad
  letI := Q.full.wo
  letI := P.full.wo
  have lo := earn i (reset bad (rung (n:=n+1) (by omega)) (prices (by omega)) 0)
  by_contra! lt
  have small : rank Q i - d < α := by
    apply (isNormal_add_right d).strictMono.lt_iff_lt.mp
    rwa [Ordinal.add_sub_cancel_of_le lo]
  obtain ⟨j,e⟩ := typein_surj P.full.lt (small.trans_le host)
  change rank P j = _ at e
  obtain ⟨s,mi,le,dom⟩ := R5KFairSpan.segment i lo e.ge
  have no : ¬Charge o' n P (s.map i) := fun c => small.not_ge ((a c).trans (le.trans_eq e))
  have two := reset bad (rung (n:=n+1) (by omega)) (prices (by omega)) 2
  obtain ⟨z,y,mz,l,nm,t⟩ := slice s mi (by omega) no two
  exact nm ((dom y).mpr ⟨earn _ t,((typein_lt_typein Q.full.lt).mpr l).le.trans
    ((dom z).mp mz).2⟩)

theorem splitFloor (l : ∀ ⦃Q i⦄, PairAt o n Q i → α ≤ rank Q i) :
    Floor o n α ∨ R5KFairSpan.Floor o n α := by
  by_cases h : Floor o n α
  · exact .inl h
  unfold Floor at h
  push Not at h
  obtain ⟨P,i,c,a⟩ := h
  right
  intro Q j k
  rcases le_total (rank Q j) (rank P i) with le|le
  · exact (a.not_ge (l (Q:=P) (i:=i) ⟨c,k.above le⟩)).elim
  exact l ⟨c.above le,k⟩

theorem raise {n : ℕ} (h : R5KFairLevels.Force (J n) α) (pos : 0 < α) (k : ℕ) :
    R5KFairLevels.Force (J (n+k)) (α * omega0 ^ (k : O)) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [R5KFairCompile.castNext,opow_succ,← mul_assoc]
    have lt := prices (Nat.lt_succ_self (n+k))
    exact ih.raise (mul_pos pos (opow_pos _ omega0_pos)) ⟨.rung _,ih.floor.trans lt.le⟩ lt

structure Prices (o : OrderD) (μ : ℕ → O) : Prop where
  law : ∀ n P i, PairAt o (15+n) P i ↔ μ n ≤ rank P i
  pos : ∀ n, 0 < μ n
  jump : ∀ n k : ℕ, μ n * omega0 ^ (k : O) ≤ μ (n+2+k)

theorem pricesExist (h : Lasts o P) : ∃ μ, Prices o μ := by
  letI := P.full.wo
  have first (n : ℕ) : ∃ i, PairAt o (15+n) P i ∧
      ∀ ⦃Q j⦄, PairAt o (15+n) Q j → rank P i ≤ rank Q j := by
    obtain ⟨i,a,b⟩ := P.full.wo.wf.has_min {i | PairAt o (15+n) P i} (h _)
    refine ⟨i,a,?_⟩
    intro Q j c
    by_contra! l
    obtain ⟨z,k,e⟩ := predecessor P l
    exact b z (c.above e.ge) k
  choose f g using first
  let μ := fun n => rank P (f n)
  have pos (n : ℕ) : 0 < μ n :=
    one_pos.trans_le (floor R5KFairLevels.one ((g n).1.1.lower (by omega)))
  refine ⟨μ,fun n Q i => ⟨fun a => (g n).2 a,fun l => (g n).1.above l⟩,pos,?_⟩
  intro n k
  have low : μ n ≤ P.full.otp := (typein_lt_type P.full.lt (f n)).le
  rcases splitFloor (g n).2 with a|a
  · exact floor (raise (gain a (by omega) low) (pos n) k) ((g (n+2+k)).1.1.lower (by omega))
  exact ((a.gain (by omega) low).iter (pos n) k).floor ((g (n+2+k)).1.2.lower (by omega))

#print axioms pricesExist
end R5KFairBoundary
