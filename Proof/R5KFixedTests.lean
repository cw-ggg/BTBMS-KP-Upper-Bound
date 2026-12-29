import R5KFixedTestsMenu
set_option autoImplicit false
noncomputable section
namespace R5KFixedTests
open Ordinal OmegaY.PTO.Gap R5KVarySeed.Game
open R5KWorlds (rank)
open R5KFairCompile (OrderD)
open R5KFairBoundary (peak PairAt Dom)
open R5KFairCheckpoint (target)
open R5KLowerRestart.FairRun (graph)
open R5KVarySeed.Fixed (cap)
open R5KVarySeed.Strip (omegaZeta)
variable {o : OrderD} {P Q R : Declared.Order} {i : Dom P}

/-- 一个程序上固定一档就能排除全域的三方共同收费，足以给原图脚本。 -/
theorem script {n : ℕ} (a : ∀ j, ¬(PairAt o n Q j ∧ Dynamic o n Q j)) : graph.Script o Q := by
  letI := Q.full.wo
  let m := 15+n
  have f {P : Declared.Order} {i : ℕ} (p : PairAt o m P i) (d : Dynamic o m P i) :
      Q.full.otp ≤ rank P i := by
    by_contra! h
    obtain ⟨j,e⟩ := typein_surj Q.full.lt h
    exact a j ⟨(p.above e.ge).lower (Nat.le_add_left ..),(d.above e.ge).lower (Nat.le_add_left ..)⟩
  by_cases t : Floor o m Q.full.otp
  · exact scriptAt (gain t (Nat.le_add_right ..) (P:=Q) le_rfl) le_rfl o
  unfold Floor at t
  push Not at t
  obtain ⟨P,i,d,l⟩ := t
  have b : ∀ ⦃R j⦄, PairAt o m R j → Q.full.otp ≤ rank R j := by
    intro R j p
    rcases le_total (rank P i) (rank R j) with e|e
    · exact f p (d.above e)
    exact (l.not_ge (f (p.above e) d)).elim
  rcases R5KFairBoundary.splitFloor b with u|u
  · exact R5KFairLevels.scriptAt (R5KFairBoundary.gain u (Nat.le_add_right ..) (P:=Q) le_rfl) le_rfl o
  exact u.script le_rfl

/-- 精确区别程序逐点与一档全域。 -/
theorem uniform_iff (l : cap ≤ Q.otp) (k : Q.otp < target) :
    (∃ n, ∀ j, ¬(PairAt o n Q j ∧ Dynamic o n Q j)) ↔ Joint o Q.otp := by
  by_cases h : Cofinal o
  · exact iff_of_true (necessary h l k) (h _ k)
  obtain ⟨μ,ν,a⟩ := obstruction h
  rw [a.joint,lt_iff_not_ge,← a.lasts]
  simp only [not_forall,not_exists]

theorem exactEnd (h : Host P) (c : Cut P Q i cap) :
    (∃ n, ∀ j, ¬(PairAt o n Q j ∧ Dynamic o n Q j)) ↔ ¬Triple o P i.val := by
  rw [uniform_iff c.original.ge (c.original.trans_lt (range.2.2.1.trans range.2.2.2)),
    c.original,← c.atFull,jointPoint h.2.2.1]

theorem endpointScript (h : Host P) (c : Cut P Q i cap) (a : ¬Triple o P i.val) :
    graph.Script o Q := by
  obtain ⟨_,u⟩ := (exactEnd h c).mpr a
  exact script u

theorem squareRange : cap < cap * cap ∧ cap * cap < OneY.PairPTO.alpha := by
  have p := R5KVarySeed.Fixed.large.trans zetaCap
  have t := (isNormal_mul_right (one_pos.trans p)).strictMono p
  rw [mul_one] at t
  exact ⟨t,R5KIndexedHost.mulLt range.2.2.1 range.2.2.1⟩

/-- 动态测试恰在端点失败，或一次跨过直至平方严格以下的整段。 -/
theorem dynamicGap (h : Host P) (c : Cut P Q i cap) (o : OrderD) :
    ((∀ n, Dynamic o n P i.val) ∧ ∃ ν, Prices o ν ∧ peak ν = cap) ∨
    ((∃ n, ¬Dynamic o n P i.val) ∧ ∀ x < cap * cap, OpenAt o x) := by
  by_cases a : ∀ n, Dynamic o n P i.val
  · obtain ⟨ν,b⟩ := pricesExist (P:=P) fun n => ⟨_,a n⟩
    exact .inl ⟨a,ν,b,le_antisymm (((b.all P i.val).mp a).trans_eq c.atFull) b.bottom⟩
  obtain ⟨n,t⟩ := not_forall.mp a
  refine .inr ⟨⟨n,t⟩,fun x l => ⟨P,i.val,n,h.2.2.1,t,?_⟩⟩
  rw [c.atFull]
  exact l.trans_le (mul_le_mul_left (Order.lt_succ _).le _)

theorem squareScript (h : Host P) (c : Cut P Q i cap) {n : ℕ}
    (a : ¬Dynamic o n P i.val) (l : R.otp < cap * cap) : graph.Script o R := by
  have big : R5KFairCheckpoint.upper < cap := R5KIndexedHost.lowerZeta.trans zetaCap
  have bound : R.full.otp < cap * cap := by
    have t := (R5KFairLevels.padding R).trans_lt (add_lt_add_right l omega0)
    have e : omega0 + cap * cap = cap * cap := R5KIndexedHost.absorb (big.trans squareRange.1).le
    exact t.trans_eq e
  have t := (dynamicGap h c o).resolve_left (fun p => a (p.1 n))
  obtain ⟨m,x,f,k⟩ := (t.2 _ bound).bound
  exact scriptAt f k.le o

#print axioms exactEnd
#print axioms endpointScript
#print axioms dynamicGap
#print axioms squareScript
end R5KFixedTests
