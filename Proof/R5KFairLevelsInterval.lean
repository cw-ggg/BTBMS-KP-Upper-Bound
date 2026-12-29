import R5KFairLevelsCuts

/-! Iterating the price interval and removing the padding condition. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairLevels
open R5KLowerGap R5KWorlds OmegaY.PTO.Gap Ordinal
open R5KLowerRestart.FairRun (graph X)
open R5KFairCompile (OrderD castNext)
open OneY.PairPTO.ACA

def bound : O := omega0 ^ degree 5
def power (n : ℕ) : O := omega0 ^ (degree 4 * (n : O))

theorem stages (n : ℕ) : Force (J (15+n)) (power n) := by
  induction n with
  | zero => simpa [power] using one
  | succ n ih =>
    rw [power,castNext,Ordinal.mul_succ,opow_add]
    exact rungStep ih (opow_pos _ omega0_pos)

theorem cofinal {x : O} (l : x < bound) : ∃ n, x < power n := by
  have eq : degree 5 = degree 4 * omega0 := by
    rw [degree,castNext 4,opow_succ]; rfl
  rw [bound,eq] at l
  have normal := (isNormal_opow one_lt_omega0).comp
    (isNormal_mul_right (show 0 < degree 4 from opow_pos _ omega0_pos))
  obtain ⟨r,m,k⟩ := (normal.lt_iff_exists_lt isSuccLimit_omega0).mp l
  obtain ⟨n,rfl⟩ := lt_omega0.mp m
  exact ⟨n,k⟩

theorem higher : omega0 ^ omega0 < bound := by
  have h := (isNormal_opow one_lt_omega0).strictMono (show (1 : O) < (5 : ℕ) from
    Nat.one_lt_cast.mpr (by decide))
  change omega0 ^ (1 : O) < degree 5 at h
  rw [opow_one] at h
  exact (isNormal_opow one_lt_omega0).strictMono h

/-- Unused numbers are padded at the front, in ordinary natural order. -/
theorem padding (Q : Declared.Order) : Q.full.otp ≤ omega0 + Q.otp := by
  classical
  letI := Q.full.wo
  letI := Q.wo
  let D := Descent.inside standard Q.dom
  let r (x y : {i // D i}) := standard Q.rel x.val y.val
  let f (i : ℕ) : O := if h : D i then omega0 + typein r ⟨i,h⟩ else i
  have mono (i j : ℕ) (l : Q.full.lt i j) : f i < f j := by
    change Declared.padded standard Q.dom Q.rel i j at l
    by_cases y : D j
    · rw [show f j = omega0 + typein r ⟨j,y⟩ from dif_pos y]
      by_cases x : D i
      · rw [show f i = omega0 + typein r ⟨i,x⟩ from dif_pos x]
        exact add_lt_add_right ((typein_lt_typein r).mpr ((Declared.within x y).mp l)) _
      rw [show f i = (i : O) from dif_neg x]
      exact (natCast_lt_omega0 _).trans_le le_self_add
    obtain ⟨x,g⟩ := (Declared.outside y).mp l
    rw [standard_less] at g
    rw [show f i = (i : O) from dif_neg x,show f j = (j : O) from dif_neg y]
    exact Nat.cast_lt.mpr g
  have le (i : ℕ) : rank Q i ≤ f i := by
    induction i using Q.full.wo.wf.induction with
    | h i ih =>
      apply le_of_not_gt
      intro lt
      obtain ⟨j,l,e⟩ := predecessor Q lt
      exact (mono j i l).not_ge (e ▸ ih j l : f i ≤ f j)
  apply le_of_not_gt
  intro lt
  obtain ⟨i,e⟩ := typein_surj Q.full.lt lt
  have upper : f i < omega0 + Q.otp := by
    unfold f
    split
    · exact add_lt_add_right (typein_lt_type _ _) _
    exact (natCast_lt_omega0 _).trans_le le_self_add
  exact upper.not_ge (e ▸ le i : omega0 + Q.otp ≤ f i)

theorem smallFull {Q : Declared.Order} (h : Q.otp < bound) : Q.full.otp < bound := by
  have l := (isNormal_opow one_lt_omega0).strictMono (show (1 : O) < omega0 from one_lt_omega0)
  change omega0 ^ (1 : O) < omega0 ^ omega0 at l
  rw [opow_one] at l
  exact (padding Q).trans_lt (isPrincipal_add_omega0_opow _ (l.trans higher) h)

theorem script {Q : Declared.Order} (o : OrderD) (h : Q.otp < bound) : graph.Script o Q := by
  obtain ⟨n,l⟩ := cofinal (smallFull h)
  exact scriptAt (stages n) l.le o

#print axioms stages
#print axioms script
end R5KFairLevels
