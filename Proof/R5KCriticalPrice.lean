import R5KCriticalGrid
import R5KFairRepairSource

/-! 同侧低档的左乘在原档内完成。 -/
set_option autoImplicit false
noncomputable section
namespace R5KCritical
open R5KLowerGap R5KWorlds R5KFairBoundary R5KFairRepair Ordinal OmegaY.PTO.Gap
open R5KFairCompile (OrderD)
open R5KFairLevels (O Force)
open R5KFairSpan (Gain Charged)
open R5KFairCheckpoint (Charge)
open R5KLowerRestart.FairRun (graph)
variable {o : OrderD} {Q : Declared.Order} {ρ : Valuation} {i n q k : ℕ}
  {α β : O} {μ ξ ν : ℕ → O}

theorem increasing (h : R5KFairOneTest.Packed o ρ Q n i) : Increasing Q i ρ := by
  letI := Q.full.wo
  intro x y l b
  rcases l.lt_or_eq with t|e
  · exact (h.strict b ((typein_lt_typein _).mp t)).le
  rw [(typein_inj Q.full.lt).mp e]

theorem oldProduct (hi : 22 ≤ n) (lo : 17 ≤ q) (lt : q < n) (b : 0 < β)
    (x : R5KFairSpan.Floor o n α) (y : R5KFairSpan.Floor o q β) :
    R5KFairSpan.Floor o n (β * α) := by
  rintro P j ⟨_,_,c,a,m,e⟩
  obtain ⟨_,_,_,l,t,d,_,u,r⟩ := R5KFairOneTest.Old.normalize (k:=n-22) (by omega) c m e
  exact (Old.multiply b lo lt r ⟨a,u,by rwa [d]⟩ (increasing t) x y).trans l

theorem keyProduct (hi : 22 ≤ n) (lo : 17 ≤ q) (lt : q < n) (b : 0 < β)
    (x : Floor o n α) (y : Floor o q β) : Floor o n (β * α) := by
  intro P j z
  obtain ⟨_,_,_,c,a,m,e⟩ := FiniteKeys.flatten z
  obtain ⟨_,_,_,l,t,d,_,u,r⟩ := R5KFairOneTest.Keys.normalize (k:=n-22) (by omega) c m e
  exact (Keys.multiply b lo lt r ⟨a,u,by rwa [d]⟩ (increasing t) x y).trans l

theorem commuteNat (β : O) (k : ℕ) : β ^ (k : O) * β = β * β ^ (k : O) := by
  induction k with
  | zero => simp
  | succ k ih => rw [R5KFairCompile.castNext,opow_succ,ih,mul_assoc,ih]

theorem powers (b : 1 < β) (h : ∀ k : ℕ, β ^ (k : O) ≤ α) : β ^ omega0 ≤ α := by
  by_contra! l
  obtain ⟨y,t,r⟩ := ((isNormal_opow b).lt_iff_exists_lt isSuccLimit_omega0).mp l
  obtain ⟨k,rfl⟩ := lt_omega0.mp t
  exact r.not_ge (h k)

theorem oldPower (hi : 22 ≤ n) (lo : 17 ≤ q) (lt : q < n) (b : 1 < β)
    (y : R5KFairSpan.Floor o q β) : Gain o n (β ^ omega0) := by
  apply R5KFairOneTest.Old.gain _ (by omega)
  have low (k : ℕ) : R5KFairSpan.Floor o n (β ^ (k : O)) := by
    induction k with
    | zero =>
      rw [Nat.cast_zero,opow_zero]
      exact fun _ _ c => b.le.trans (y (c.lower lt.le))
    | succ k ih =>
      rw [R5KFairCompile.castNext,opow_succ,commuteNat]
      exact oldProduct hi lo lt (one_pos.trans b) ih y
  exact fun _ _ c => powers b (fun k => low k c)

theorem keyPower (hi : 22 ≤ n) (lo : 17 ≤ q) (lt : q < n) (b : 1 < β)
    (y : Floor o q β) : Force (J n) (β ^ omega0) := by
  apply R5KFairOneTest.Keys.gain (o:=o) _ (by omega)
  have low (k : ℕ) : Floor o n (β ^ (k : O)) := by
    induction k with
    | zero =>
      rw [Nat.cast_zero,opow_zero]
      exact fun _ _ c => b.le.trans (y (c.lower lt.le))
    | succ k ih =>
      rw [R5KFairCompile.castNext,opow_succ,commuteNat]
      exact keyProduct hi lo lt (one_pos.trans b) ih y
  exact fun _ _ c => powers b (fun k => low k c)

theorem advance (hi : 22 ≤ n) (lo : 17 ≤ q) (lt : q < n) (b : 1 < β)
    (h : Force (J q) β ∨ Gain o q β) : Force (J n) (β ^ omega0) ∨ Gain o n (β ^ omega0) := by
  rcases h with h|h
  · exact .inl (keyPower (o:=o) hi lo lt b (fun _ _ => R5KFairCheckpoint.floor h))
  exact .inr (oldPower hi lo lt b h.floor)

theorem iterate (lo : 21 ≤ q) (b : 1 < β) (h : Force (J q) β ∨ Gain o q β) (k : ℕ) :
    let a := β ^ (omega0 ^ (k : O))
    Force (J (q+k)) a ∨ Gain o (q+k) a := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    simp only [R5KFairCompile.castNext,opow_succ,opow_mul]
    exact advance (by omega) (by omega) (by omega)
      (one_lt_opow.mpr ⟨b,(opow_pos _ omega0_pos).ne'⟩) ih

theorem liftPoint (lo : 21 ≤ q) (b : 1 < β) (h : Force (J q) β ∨ Gain o q β)
    (l : Q.full.otp ≤ β ^ (omega0 ^ (k : O))) : graph.Script o Q := by
  rcases iterate lo b h k with f|g
  · exact R5KFairLevels.scriptAt f l o
  exact g.floor.script l

theorem amplify (lo : 21 ≤ q) (b : 1 < β) (h : Force (J q) β ∨ Gain o q β)
    (l : Q.otp < β ^ (omega0 ^ omega0)) : graph.Script o Q := by
  let f := (isNormal_opow b).comp (isNormal_opow one_lt_omega0)
  obtain ⟨x,lt,hx⟩ := (f.lt_iff_exists_lt isSuccLimit_omega0).mp l
  obtain ⟨k,rfl⟩ := lt_omega0.mp lt
  have s : Q.otp < β ^ (omega0 ^ (k : O)) := hx
  let a := β ^ (omega0 ^ ((k+1 : ℕ) : O))
  have lt' : Q.otp < a := s.trans (f.strictMono (Nat.cast_lt.mpr (Nat.lt_succ_self k)))
  have big : omega0 ≤ a := by
    have m : omega0 ≤ omega0 ^ ((k+1 : ℕ) : O) := by
      simpa using opow_le_opow_right omega0_pos
        (show (1 : O) ≤ ((k+1 : ℕ) : O) by exact_mod_cast Nat.succ_pos k)
    exact (Ordinal.right_le_opow _ b).trans (opow_le_opow_right (one_pos.trans b) m)
  apply liftPoint (k:=k+2) lo b h
  rw [R5KFairCompile.castNext,opow_succ,opow_mul]
  apply (R5KFairLevels.padding Q).trans
  have two : (2 : O) ≤ omega0 := by simpa using (natCast_lt_omega0 2).le
  have j := add_le_add big lt'.le
  rw [← Ordinal.mul_two] at j
  apply j.trans
  have a2 := two.trans big
  exact (mul_le_mul_right a2 a).trans (by
    have t := opow_le_opow_right (omega0_pos.trans_le big) two
    rwa [← one_add_one_eq_two,opow_add,opow_one] at t)

theorem jump (a : Boundary o μ) (h : 6 ≤ n) : μ n ^ omega0 ≤ μ (n+1) := by
  have one : 1 < μ n := by
    have t : 1 ≤ μ 0 := by
      rw [← show Order.succ (0 : O) = 1 from zero_add _]; exact Order.succ_le_iff.mpr (a.pos 0)
    exact t.trans_lt (R5KFairOneTest.strictMono a (by omega))
  exact R5KFairOneTest.upper a (advance (by omega) (by omega) (by omega) one (R5KFairOneTest.pays a.toPrices n))

/-- 降一档方有增益的条件可以消去。两侧各按本身的阈值计算。 -/
theorem fixed (s : Split o μ ξ ν) (host : Lasts o Q) (hi : 7 ≤ n) (lo : 2 ≤ q) (lt : q < n) :
    ξ q * ξ n = ξ n ∧ ν q * ν n = ν n := by
  letI := Q.full.wo
  have l := (s.both.lasts _).mp host
  have ord (k) := ((s.both.strict k).trans_le l).trans_le Q.bound
  have old (k) : ξ k < Q.full.otp := (le_max_left _ _).trans_lt ((s.each k).symm.trans_lt (ord k))
  have key (k) : ν k < Q.full.otp := (le_max_right _ _).trans_lt ((s.each k).symm.trans_lt (ord k))
  obtain ⟨i,a⟩ := typein_surj Q.full.lt (old n)
  obtain ⟨j,b⟩ := typein_surj Q.full.lt (key n)
  obtain ⟨u,c⟩ := typein_surj Q.full.lt (key q)
  have t : 1 ≤ ν q := (R5KFairCheckpoint.floor R5KFairLevels.one
    (((s.keys.law q Q u).mpr c.ge).lower (by omega))).trans_eq c
  have p : 1 ≤ ξ q := by
    rw [← show Order.succ (0 : O) = 1 from zero_add _]; exact Order.succ_le_iff.mpr (s.old.pos q)
  constructor
  · refine le_antisymm ?_ (by simpa using mul_le_mul_left p (ξ n))
    exact (oldProduct (n:=15+n) (q:=15+q) (by omega) (by omega) (by omega) (s.old.pos q)
      (fun P z => (s.old.law n P z).mp) (fun P z => (s.old.law q P z).mp)
      ((s.old.law n Q i).mpr a.ge)).trans_eq a
  · refine le_antisymm ?_ (by simpa using mul_le_mul_left t (ν n))
    exact (keyProduct (n:=15+n) (q:=15+q) (by omega) (by omega) (by omega) (one_pos.trans_le t)
      (fun P z => (s.keys.law n P z).mp) (fun P z => (s.keys.law q P z).mp)
      ((s.keys.law n Q j).mpr b.ge)).trans_eq b

theorem shape {δ : O} (hi : omega0 < δ) (h : ∀ x < δ, x ^ omega0 < δ) :
    ∃ γ : O, Order.IsSuccLimit γ ∧ δ = omega0 ^ (omega0 ^ γ) := by
  have principal : IsPrincipal (· * ·) δ := by
    intro x y l k
    let b := max omega0 (max x y)
    have t : omega0 ≤ b := le_max_left ..
    have j : (2 : O) ≤ omega0 := by simpa using (natCast_lt_omega0 2).le
    have z := (opow_le_opow_right (omega0_pos.trans_le t) j).trans_lt (h b (max_lt hi (max_lt l k)))
    rw [← one_add_one_eq_two,opow_add,opow_one] at z
    exact (mul_le_mul_left ((le_max_left x y).trans (le_max_right omega0 _)) y).trans_lt
      ((mul_le_mul_right ((le_max_right x y).trans (le_max_right omega0 _)) b).trans_lt z)
  rcases isPrincipal_mul_iff_le_two_or_omega0_opow_opow.mp principal with low|⟨γ,e⟩
  · exact ((show (2 : O) < δ by simpa using (natCast_lt_omega0 2).trans hi).not_ge low).elim
  change omega0 ^ (omega0 ^ γ) = δ at e
  refine ⟨γ,Ordinal.isSuccLimit_iff.mpr ⟨?_,Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩,e.symm⟩
  · rintro rfl; simp at e; exact hi.ne e
  intro x l
  have step := (isNormal_opow one_lt_omega0).strictMono
  have r := h _ ((step (step l)).trans_eq e)
  apply step.lt_iff_lt.mp
  apply step.lt_iff_lt.mp
  rw [opow_succ,opow_mul,e]
  exact r

theorem closed (a : Boundary o μ) : ∀ x < peak μ, x ^ omega0 < peak μ := by
  intro x h
  obtain ⟨k,z⟩ := Ordinal.lt_iSup_iff.mp h
  have l := z.trans_le ((R5KFairOneTest.strictMono a).monotone (Nat.le_add_right k 6))
  exact (opow_le_opow_left _ l.le).trans_lt ((jump a (n:=k+6) (by omega)).trans_lt (a.toPrices.strict _))

theorem criticalShape (a : Boundary o μ) :
    ∃ γ : O, Order.IsSuccLimit γ ∧ R5KFairOverflow.Deep.cap ≤ γ ∧ peak μ = omega0 ^ (omega0 ^ γ) := by
  obtain ⟨γ,t,e⟩ := shape (mass_big.trans_le a.toPrices.bottom) (closed a)
  refine ⟨γ,t,?_,e⟩
  apply (opow_le_opow_iff_right one_lt_omega0).mp
  apply (opow_le_opow_iff_right one_lt_omega0).mp
  have j : omega0 ^ R5KFairOverflow.Deep.cap = R5KFairOverflow.Deep.cap := R5KFairOverflow.Deep.fix 3
  rw [j,j,← e]
  exact R5KFairOneTest.high a
end R5KCritical
