import R5KFairCompileLex
import R5KFairCompileTrace

/-! A genuine limit of the finite stack argument. Some actual finite
sources escape *every* finite lexicographic partition of the full order. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairCompile
open R5KLowerGap R5KLowerRestart.FairRun R5KWorlds R5KLogic Ordinal
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OneY.PairPTO GapStudy.Separation
open OneY.PairPTO.ACA.Second R4Logic

variable {Q : Declared.Order} {n : ℕ} {U : ℕ → Prop}

def scale (n : ℕ) : Ordinal.{0} := omega0 ^ (n : Ordinal)
theorem castNext (j : ℕ) : ((j+1 : ℕ) : Ordinal.{0}) = Order.succ (j : Ordinal) := by
  rw [Nat.cast_add_one]; rfl

theorem labels (h : Levels Q n U) : ∃ f : ℕ → Ordinal.{0}, (∀ i, U i → f i < scale n) ∧
    ∀ i j, U i → U j → Q.full.lt i j → f i < f j := by
  induction h with
  | zero no =>
    exact ⟨fun _ => 0,fun _ _ => opow_pos _ omega0_pos,fun i j hi hj l => (no j i hj hi l).elim⟩
  | @next n D u mono _ ih =>
    choose f cap inc using ih
    refine ⟨fun i => scale n * (u i : Ordinal) + f (u i) i,?_,?_⟩
    · intro i hi
      have a := add_lt_add_right (cap (u i) i ⟨hi,rfl⟩) (scale n * (u i : Ordinal))
      rw [← Ordinal.mul_succ] at a
      apply a.trans_le
      rw [scale,scale,castNext,opow_succ]
      exact mul_le_mul_right (Order.succ_le_iff.mpr (natCast_lt_omega0 _)) _
    intro i j hi hj lt
    rcases (mono j i hj hi lt).lt_or_eq with l|e
    · have a := add_lt_add_right (cap (u i) i ⟨hi,rfl⟩) (scale n * (u i : Ordinal))
      rw [← Ordinal.mul_succ,← castNext] at a
      exact a.trans_le ((mul_le_mul_right (Nat.cast_le.mpr l) _).trans le_self_add)
    dsimp only; rw [e]
    exact add_lt_add_right (inc (u j) i j ⟨hi,e⟩ ⟨hj,rfl⟩ lt) _

theorem bounded (h : Levels Q n (fun _ => True)) : Q.otp ≤ scale n := by
  letI := Q.full.wo
  obtain ⟨f,k,m⟩ := labels h
  have le (i : ℕ) : rank Q i ≤ f i := by
    induction i using Q.full.wo.wf.induction with
    | h i ih =>
      apply le_of_not_gt; intro lt
      obtain ⟨j,l,e⟩ := predecessor Q lt
      exact (m j i trivial trivial l).not_ge (e ▸ ih j l : f i ≤ f j)
  apply Q.bound.trans
  apply le_of_not_gt; intro lt
  obtain ⟨i,e⟩ := typein_surj Q.full.lt lt
  exact (k i trivial).not_ge (e ▸ le i : scale n ≤ f i)

theorem outside : ∃ Q : Declared.Order, Bare.proves Schema.KNamed Q ∧
    omega0 ^ omega0 < Q.otp ∧ ∀ n, ¬Levels Q n (fun _ => True) := by
  have low : seedRank 3 ≤ Bare.pto Schema.KNamed :=
    (Bare.global_lower (by decide : 0 < 2)).trans
      (Bare.pto_le fun _ p => Bare.otp_le (Schema.global_to_K (k := 1) p))
  have pos : (1 : Ordinal) ≤ seedRank 2 := by
    rw [← show Order.succ (0 : Ordinal) = 1 from zero_add _]
    exact Order.succ_le_iff.mpr (bot_le.trans_lt (seedRank_strict (by decide : 0 < 2)))
  have le := opow_le_opow_right omega0_pos pos
  rw [opow_one,seed_fixed (by decide : 0 < 1)] at le
  have a := opow_le_opow_right omega0_pos le
  rw [seed_fixed (by decide : 0 < 1)] at a
  have high := a.trans_lt ((seedRank_strict (by decide : 2 < 3)).trans_le low)
  by_contra! no
  apply high.not_ge
  apply Bare.pto_le
  intro Q pr
  apply le_of_not_gt; intro lt
  obtain ⟨n,h⟩ := no Q pr lt
  exact lt.not_ge ((bounded h).trans (opow_le_opow_right omega0_pos (natCast_lt_omega0 n).le))

theorem sourceOutside : ∃ (Q : Declared.Order) (F : Set Formula)
    (d : Tree F false true [goal Q]) (m : ℕ), F.Finite ∧ F ⊆ Source.theory ∧
    2 ≤ m ∧ d.height + 1 < m ∧ d.cuts < m ∧ omega0 ^ omega0 < Q.otp ∧
    ∀ n, ¬Levels Q n (fun _ => True) := by
  obtain ⟨Q,p,hi,no⟩ := outside
  obtain ⟨F,d,m,f,s,t,l,c⟩ := finite_budget (root_of_proof Q p)
  exact ⟨Q,F,d,m,f,s,t,l,c,hi,no⟩

#print axioms bounded
#print axioms sourceOutside
end R5KFairCompile

namespace R5KFairCompile
open R5KLowerGap R5KLowerRestart.FairRun R5KLogic Ordinal
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin GapStudy.Separation
open OneY.PairPTO.ACA.Second R4Logic

/-- A common source would have to fail for every membership body. The
source is chosen first. The paid query and its world can depend on B. -/
theorem frontier (ac : Acc BTBMS.Std.lt tip) : Bare.pto Schema.KNamed < rho ac ∨
    ∃ (Q : Declared.Order) (F : Set Formula) (d : Tree F false true [goal Q]) (m : ℕ),
      Bare.proves Schema.KNamed Q ∧ F.Finite ∧ F ⊆ Source.theory ∧ 2 ≤ m ∧
      d.height+1 < m ∧ d.cuts < m ∧ (∀ n, ¬Levels Q n (fun _ => True)) ∧
      ∀ (B : Body) (M : ℕ), ∃ L ≥ M, Atomic B (order ac) Q F L := by
  by_cases h : Bare.pto Schema.KNamed < rho ac
  · exact .inl h
  right
  have must : ∃ Q, Bare.proves Schema.KNamed Q ∧ ¬graph.Script (order ac) Q := by
    by_contra! all
    have common : Bare.pto Schema.KNamed ≤ Graph.pos (order ac) graph.a := by
      letI := order ac
      apply Bare.pto_le
      intro Q pr
      obtain ⟨_,A,r,n,k,c,p⟩ := all Q pr
      obtain ⟨x,v,l,m,e⟩ := graph.pair n
      have inc : StrictMono (Graph.pos (order ac)) := fun _ _ t => (typein_lt_typein _).mpr t
      exact (Arena.read r inc c (p x v l e)).trans (Order.succ_le_iff.mpr (inc m))
    letI := order ac
    exact h (common.trans_lt ((typein_lt_type _ graph.a).trans_le (fits ac)))
  obtain ⟨Q,pr,no⟩ := must
  obtain ⟨F,d,m,fin,sub,t,ht,cuts⟩ := finite_budget (root_of_proof Q pr)
  refine ⟨Q,F,d,m,pr,fin,sub,t,ht,cuts,fun _ l => no (script _ l),?_⟩
  intro B M
  obtain ⟨L,k,h⟩ := (analyse B (order ac) d fin (m := m+M) (by omega) (by omega)).resolve_left no
  exact ⟨L,by unfold width at k; omega,h⟩

#print axioms frontier
end R5KFairCompile
