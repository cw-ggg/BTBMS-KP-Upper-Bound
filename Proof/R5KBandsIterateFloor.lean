import R5KBandsIterateSpectrum
import R5KGraphCeilingTop

/-! 每一档都是对所有端点取最小值。 -/
set_option autoImplicit false
noncomputable section
namespace R5KBandsIterate
open R5KLowerRestart R5KLowerRestart.FairRun OmegaY.PTO Gap R5KFullRoute Ordinal
open R5KPriceRanks.Moving (C val)
open R5KGraphCeiling (atFloor floor_le increasing subrank)

abbrev endpoint := R5KGraphCeiling.floor
abbrev threshold := R5KGraphCeiling.limit

theorem localGap (o : OrderD) (n : ℕ) {ξ : O} (l : ξ < endpoint o n) :
    ∃ p E : C, Root p p E ∧ endpoint o n ≤ pos o p ∧
      limit ξ ≤ pos o p ∧ pos o p < endpoint o (n+5) := by
  letI := o
  obtain ⟨v,⟨x,lt,e⟩,t⟩ := atFloor o (n+5)
  have sm : v < graph.a := (typein_lt_typein _).mp
    (t.trans_lt ((R5KGraphCeiling.below o _).trans_le (R5KGraphCeiling.upper o)))
  let p : C := ⟨x,lt.trans sm⟩
  let E : C := ⟨v,sm⟩
  have r : Root p p E := root (R5KFairCompile.lower e (by omega))
  obtain ⟨y,m,j⟩ := graph.reflect n e (R5KLowerGap.between _).1 (R5KLowerGap.prices (by omega))
  have low : endpoint o n ≤ pos o p := (floor_le (o:=o) (v:=x)
    ⟨⟨y,m.trans x.property⟩,m,j⟩).trans_eq (subrank o p).symm
  refine ⟨p,E,r,low,?_,(subrank o p).trans_lt (((typein_lt_typein _).mpr lt).trans_eq t)⟩
  apply Ordinal.iSup_le
  intro i
  suffices cross^[i] ξ < pos o p from this.le
  induction i with
  | zero => exact l.trans_le low
  | succ i ih => rw [Function.iterate_succ_apply']; exact r.closed o ih ih

theorem gap (o : OrderD) (n : ℕ) : limit (endpoint o n) < endpoint o (n+6) := by
  obtain ⟨_,_,_,_,l,b⟩ := localGap o (n+1) (increasing o (Nat.lt_succ_self n))
  exact l.trans_lt b

theorem earlier (o : OrderD) {x : O} (l : x < threshold o) : limit x < threshold o := by
  obtain ⟨n,h⟩ := Ordinal.lt_iSup_iff.mp l
  obtain ⟨_,_,_,_,a,b⟩ := localGap o n h
  exact (a.trans_lt b).trans (R5KGraphCeiling.below o _)

theorem passage (o : OrderD) : limit omegaType < endpoint o 5 ∧
    endpoint o 5 < threshold o ∧ threshold o < limit (threshold o) ∧
    limit (threshold o) < cutRank o ∧ cutRank o < mass o := by
  obtain ⟨_,_,_,_,a,b⟩ := localGap o 0 (R5KGraphCeiling.first o)
  exact ⟨a.trans_lt b,R5KGraphCeiling.below o _,
    (growth _ _).trans (limit_above _),limit_lt o (R5KGraphCeiling.strict o),mass_lt o⟩

theorem repeatedly (o : OrderD) (n : ℕ) : limit^[n] omegaType < threshold o := by
  induction n with
  | zero => exact (R5KGraphCeiling.first o).trans (R5KGraphCeiling.below o _)
  | succ n ih => rw [Function.iterate_succ_apply']; exact earlier o ih

def bound := ⨆ n : ℕ, limit^[n] omegaType

theorem bound_le (o : OrderD) : bound ≤ threshold o := Ordinal.iSup_le fun n => (repeatedly o n).le

theorem uniform (Q : Declared.Order) (h : Q.otp ≤ bound) : Handles Q ∧ (OrderD → Hosted Q) := by
  have u (o : OrderD) := (h.trans (bound_le o)).trans_lt (R5KGraphCeiling.strict o)
  exact ⟨R5KPriceRanks.handles_iff.mpr (fun o => ((u o).trans (mass_lt o)).le),fun o => hosted o (u o)⟩
end R5KBandsIterate
