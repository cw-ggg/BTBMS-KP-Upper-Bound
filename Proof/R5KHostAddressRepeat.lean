import R5KHostAddressRows

/-! 加长原推导行表。同一应用程序在每个标签尾段均重新出现。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace R5KHostAddress
open Ordinal OneY.PairPTO OneY.PairPTO.ACA Calibration OmegaY.PTO.Gap
open R5KFullRoute R5KFairOrdinary R5KUniformSource Derivation R5UpperChecker
open scoped Ordinal Classical

theorem long_ticket {n : ℕ} {p : Second.Formula} (v : accepts n p) (k : ℕ) :
    ∃ m, k < m ∧ accepts m p := by
  obtain ⟨a,b⟩ := ((Set.finite_Iic k).image fun i => (payload i).2.length).bddAbove
  let L := (p,(payload n).1)::(payload n).2
  have ext (i : ℕ) : ∃ l : Rows, i ≤ l.length ∧ Derivation.Checked l := by
    induction i with
    | zero => exact ⟨[],le_rfl,trivial⟩
    | succ i ih =>
      obtain ⟨l,h,c⟩ := ih
      exact ⟨L++l,by simp [L]; omega,Derivation.append v c⟩
  obtain ⟨l,h,c⟩ := ext (a+1)
  let m := Encodable.encode ((payload n).1,(payload n).2 ++ l)
  have e : payload m = ((payload n).1,(payload n).2 ++ l) := by simp [payload,m]
  refine ⟨m,lt_of_not_ge (fun u => ?_),?_⟩
  · have r : (payload m).2.length ≤ a := b ⟨m,u,rfl⟩
    rw [e,List.length_append] at r
    omega
  rw [accepts,e]
  exact Derivation.append v c

theorem repeatStamp {T : Presentation} {n : ℕ} (p : NoSearch T.index)
    (v : Approved (stamp n T.index)) (k : ℕ) : ∃ m, k < stamp m T.index ∧ Approved (stamp m T.index) := by
  obtain ⟨m,h,e⟩ := long_ticket ((stamp_test _ _ p).mp v.1) k
  refine ⟨m,h.trans_le ((Nat.left_le_pair ..).trans (Nat.left_le_pair ..)),(stamp_test _ _ p).mpr e,?_⟩
  simpa [stamp,R5KSeedSource.tag] using v.2


theorem late (k : ℕ) {ξ : O} (l : ξ < C) :
    ∃ (Q : Declared.Order) (T : Presentation) (n : ℕ),
      SourceTree Q ∧ Q.otp = max ω ξ ∧ Seal (R5KClosure.whole Q.full) T ∧
      k < stamp n T.index ∧ Approved (stamp n T.index) ∧ epsilonAbove ξ < T.otp ∧ T.otp < C := by
  obtain ⟨Q,T,i,a,b,s,c,d,e⟩ := cofinal l
  obtain ⟨n,h,u⟩ := repeatStamp s.plain c k
  exact ⟨Q,T,n,a,b,s,h,u,d,e⟩

/-- 无须预先给 κ 与 A 的比较。 -/
theorem beyond_power (k : ℕ) : ∃ (T : Presentation) (n : ℕ), k < stamp n T.index ∧
    Approved (stamp n T.index) ∧ W ^ W < T.otp ∧ T.otp < C := by
  obtain ⟨_,T,n,_,_,_,h,v,l,e⟩ := late k
    (show W < C from lt_min R5KStrictFinal.strict (R5KBandsIterate.start o))
  exact ⟨T,n,h,v,common.1.trans l,e⟩

end R5KHostAddress
