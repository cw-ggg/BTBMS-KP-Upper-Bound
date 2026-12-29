import R5KFairLevelsStack

/-! Ordinal lower bounds on a bad point. An arbitrary tail earns its bound
first, then each additional head contributes on the right. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairLevels
open R5KLowerGap R5KWorlds BTBMS OmegaY.PTO.Gap Ordinal
open R5KLowerRestart.FairRun (graph X)
open R5KLowerRestart (Price Certificate Route)
open R5KFairCompile (D OrderD Inc Edge bank lower Tag fee castNext)

abbrev O := Ordinal.{0}
structure Valid (p : Key) : Prop where
  legal : Certificate 0 p
  floor : J 14 ≤ p

theorem rung {n : ℕ} (h : 14 ≤ n) : Valid (J n) :=
  ⟨.rung n,prices.monotone h⟩

variable {w v : World} {p q : Key} {s : List Key} {B : Body} {o : OrderD}
  {ρ : Valuation} {Q : Declared.Order} {j : ℕ} {α β : O}

theorem reset (bad : Bad B o ρ Q j (q :: s)) (leg : Valid p) (lt : p < q) (n : ℕ) :
    Bad B o ρ Q j (List.replicate n p ++ s) := by
  obtain ⟨w,h,c,m,_,e,tail⟩ := bad
  obtain ⟨u,f,k,t,d,a,l⟩ := reflect m.1 e (leg.floor.trans lt.le) {p}
  have ed : Paid q u.d.val w.d.val := by rwa [d]
  let r : Price := ⟨p,0,leg.legal⟩
  have ep : Paid p u.d.val w.d.val := Route.weaken (r := r) ed leg.legal
    ((between 14).1.trans_le leg.floor) lt.le
  obtain ⟨v,b,eq,same,paid⟩ := replicate ed (d.trans_lt m.2) lt ep
    (l (Finset.mem_singleton_self _)) (tail.future t) n
  have carry {y : R5KWorlds.NumF} (g : H B o ρ w (.num true y))
      (small : fee (.num true y) < 14) : H B o ρ v (.num true y) :=
    H.carry (t := .num true y) (H.carry g k small) b small
  exact ⟨v,⟨h.lose.down (eq.le.trans t.lt.le) (same.trans a),le_rfl,
    carry h.num (show 1 < 14 by decide),carry h.bad (show 11 < 14 by decide)⟩,paid⟩

def Earn (B : Body) (o : OrderD) (ρ : Valuation) (Q : Declared.Order)
    (s : List Key) (d : O) := ∀ i, Bad B o ρ Q i s → d ≤ rank Q i

structure Force (p : Key) (α : O) : Prop extends Valid p where
  add : ∀ {B o ρ Q s d}, Earn B o ρ Q s d → Earn B o ρ Q (p :: s) (d + α)

theorem one : Force (J 15) 1 := by
  refine ⟨rung (by decide),?_⟩
  intro B o ρ Q s d h i bad
  obtain ⟨y,l,t⟩ := descend (reset bad (rung le_rfl) (prices (by decide)) 7)
  letI := Q.full.wo
  exact Order.succ_le_iff.mpr ((h y t).trans_lt ((typein_lt_typein _).mpr l))

theorem Force.many (h : Force p α) {d : O} (e : Earn B o ρ Q s d) (n : ℕ) :
    Earn B o ρ Q (List.replicate n p ++ s) (d + α * (n : O)) := by
  induction n with
  | zero => simpa using e
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,castNext,Ordinal.mul_succ,← add_assoc]
    exact h.add ih

theorem Force.raise (h : Force p α) (pos : 0 < α) (v : Valid q) (lt : p < q) :
    Force q (α * omega0) := by
  refine ⟨v,?_⟩
  intro B o ρ Q s d e i bad
  apply le_of_not_gt
  intro l
  obtain ⟨r,m,z⟩ := (((isNormal_add_right d).comp (isNormal_mul_right pos)).lt_iff_exists_lt
    isSuccLimit_omega0).mp l
  obtain ⟨n,rfl⟩ := lt_omega0.mp m
  exact z.not_ge (h.many e n i (reset bad h.toValid lt n))

/-- No uniform stack at a limit. Each query chooses one strictly cheaper
head and a finite repetition count. -/
theorem limit (v : Valid q) (f : ℕ → Key) (a : ℕ → O)
    (lt : ∀ n, f n < q) (h : ∀ n, Force (f n) (a n))
    (cof : ∀ d x : O, x < d + α → ∃ n, x < d + a n) : Force q α := by
  refine ⟨v,?_⟩
  intro B o ρ Q s d e i bad
  apply le_of_not_gt
  intro l
  obtain ⟨n,z⟩ := cof d _ l
  exact z.not_ge ((h n).add e i (reset bad (h n).toValid (lt n) 1))

theorem band (h : Force p α) (pos : 0 < α) (v : Valid q) (f : ℕ → Key)
    (legal : ∀ n, Valid (f n)) (lo : p < f 0) (hi : ∀ n, f n < q) (inc : StrictMono f) :
    Force q (α * omega0 ^ omega0) := by
  have finite (n : ℕ) : Force (f n) (α * omega0 ^ ((n + 1 : ℕ) : O)) := by
    induction n with
    | zero =>
      rw [zero_add,Nat.cast_one,opow_one]
      exact h.raise pos (legal _) lo
    | succ n ih =>
      rw [castNext,opow_succ,← mul_assoc]
      exact ih.raise (mul_pos pos (opow_pos _ omega0_pos)) (legal _) (inc (Nat.lt_succ_self _))
  apply limit v f _ hi finite
  intro d x l
  have norm := ((isNormal_add_right d).comp (isNormal_mul_right pos)).comp
    (isNormal_opow one_lt_omega0)
  obtain ⟨r,m,z⟩ := (norm.lt_iff_exists_lt isSuccLimit_omega0).mp l
  obtain ⟨n,rfl⟩ := lt_omega0.mp m
  exact ⟨n,z.trans (norm.strictMono (Nat.cast_lt.mpr (Nat.lt_succ_self n)))⟩

/-- The original starting edge pays for the extended register. -/
theorem close {n : ℕ} (h : Force (J n) α) (l : Q.full.otp ≤ α) (B : Body) (o : OrderD) :
    (game B o 5).ClosedAt (Inc o) Q n := by
  intro ρ i w lose paid num bad
  have pay : Pay w n := Pay.lower (q := bank 5 n) paid (by unfold bank; omega)
  obtain ⟨x,m,e⟩ := pay
  let v := { w with L := insert (J n) w.L }
  have keep : Keep w v 14 id :=
    ⟨⟨fun h => h.1,fun _ _ h => h,fun _ => le_rfl,Finset.Subset.refl _,Finset.subset_insert ..,
      fun _ _ _ e => e⟩,fun _ _ _ e => e⟩
  have a : Bad B o ρ Q i [J n] :=
    ⟨v,⟨lose,le_rfl,H.carry (t := .num true (.num i)) num keep (show 1 < 14 by decide),
      H.carry (t := .num true (NumF.noneLeast Q)) bad keep (show 11 < 14 by decide)⟩,
      x,whole (w := v) m,Finset.mem_insert_self ..,e,trivial⟩
  have low : Earn B o ρ Q [] 0 := fun _ _ => bot_le
  have high := h.add low i a
  rw [zero_add] at high
  letI := Q.full.wo
  exact (typein_lt_type Q.full.lt i).not_ge (l.trans high)

theorem scriptAt {n : ℕ} (h : Force (J n) α) (l : Q.full.otp ≤ α) (o : OrderD) :
    graph.Script o Q :=
  let B : Body := fun _ _ _ _ => False
  ⟨World,game B o 5,rules B o le_rfl,_,n,close h l B o,start B o 5 _⟩

#print axioms band
#print axioms scriptAt
end R5KFairLevels
