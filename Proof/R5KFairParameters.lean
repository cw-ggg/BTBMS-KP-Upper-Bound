import R5KFairParametersSupport

/-! The same game, including its three non-source exits and its finite
source budget. A collection obstruction escapes both proved classes. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairParameters
open R5KFairCompile Function R5KLogic R5KLowerGap R5KWorlds
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic
open R5KLowerRestart.FairRun (graph)
open R5KFairFamilies (Ready allZero zero_ready single withOmega)

variable {Q : Declared.Order} {F : Set Formula} {w : World} {o : OrderD} {ρ : Valuation}
  {k L i m : ℕ} {τ : ℕ → Obj} {p : Formula}

abbrev parameterGame (o : OrderD) (d : 5 ≤ L) : graph.Public World o := publicGame body o d

inductive Residual : Formula → Prop where
  | collect {q} : Matrix true q → ¬q.free false 3 → ¬Covered q → ¬Capped q →
      Residual (Schema.collect q)
  | induction {q} : Matrix false q → ¬q.free false 1 → Residual (Schema.foundation q)

theorem classify (s : Source.Base p) (a : Ready w τ) (t : Trace body o ρ L k w (tr τ true p)) :
    Residual p := by
  cases s with
  | ext => exact (trace_ext a t).elim
  | pair => exact (trace_pair a t).elim
  | union => exact (trace_union a t).elim
  | separate m f => exact (trace_sep a m f t).elim
  | collect m f =>
    exact .collect m f (fun r => trace_collect a m f (.inl r) t)
      (fun r => trace_collect a m f (.inr r) t)
  | induction m f => exact .induction m f

def Remainder (o : OrderD) (Q : Declared.Order) (F : Set Formula) (L : ℕ) :=
  ∃ ρ i w p τ, Core body o ρ Q i L w ∧ Pay w (bank L (L+1)) ∧ p ∈ F ∧ Source.Base p ∧
    Residual p ∧ size p ≤ L ∧ Ready w τ ∧ No body o ρ w (tr τ true p) ∧
    Trace body o ρ L (L+1) w (tr τ true p)

theorem paid_exit (cap : (goal Q).depth ≤ L) (s : ∀ q ∈ F, size q ≤ L)
    (g : size Small.good.form ≤ L) (j : size Small.surjection.form ≤ L)
    (exit : Exit body o Q F L (L+1)) : Remainder o Q F L := by
  obtain ⟨ρ,i,w,z,pay,h|h⟩ := exit
  · cases h with
    | source q r b τ a n =>
      have d := s q r
      have t := track_source z pay d (Nat.lt_succ_of_le d) a n
      exact ⟨ρ,i,w,q,τ,z,pay,r,b,classify b a t,d,a,n,t⟩
    | good n => exact (good_closed z pay g (Nat.lt_succ_of_le g) n).elim
    | test _ a h => exact (test_closed a z pay j (Nat.lt_succ_of_le j) h).elim
  exact (root_closed z pay (by omega) (by omega) h).elim

theorem analyse (o : OrderD) (d : Tree F false true [goal Q]) (fin : F.Finite)
    (ht : d.height+1 < m) (cuts : d.cuts < m) :
    graph.Script o Q ∨ ∃ n, width Q m ≤ n ∧ ∀ L ≥ n, Remainder o Q F L := by
  classical
  by_cases h : graph.Script o Q
  · exact .inl h
  let n := max (width Q m) (max (fin.toFinset.sup size)
    (max (size Small.good.form) (size Small.surjection.form)))
  refine .inr ⟨n,le_max_left ..,fun L l => ?_⟩
  have budget : width Q m ≤ L := (le_max_left ..).trans l
  apply paid_exit (by unfold width at budget; omega) _ (by unfold n at l; omega)
    (by unfold n at l; omega) ((dichotomy body o (L+1) d ht cuts budget).resolve_left h)
  intro q r
  have e : size q ≤ fin.toFinset.sup size := Finset.le_sup (f := size) (by simpa using r)
  unfold n at l; omega

theorem script (o : OrderD) (d : Tree F false true [goal Q]) (fin : F.Finite)
    (ht : d.height+1 < m) (cuts : d.cuts < m) (ok : ∀ p ∈ F, ¬Residual p) : graph.Script o Q := by
  rcases analyse o d fin ht cuts with h|⟨n,_,r⟩
  · exact h
  obtain ⟨_,_,_,_,_,_,_,b,_,h,_⟩ := r n le_rfl
  exact (ok _ b h).elim

theorem contrast (o : OrderD) (L : ℕ) (d : 20 ≤ L) :
    ∃ ρ v, Lose o ρ v ∧ Pay v (bank L 21) ∧
      (∀ σ, Ready v σ → ¬No body o ρ v (tr σ true (Schema.collect single)) ∧
        ¬No body o ρ v (tr σ true (Schema.collect withOmega)) ∧
        ¬No body o ρ v (tr σ true (Schema.collect (duo 0 1 5)))) ∧
      No body o ρ v (tr allZero true Conflict.problem) ∧
      Trace body o ρ L 21 v (tr allZero true Conflict.problem) := by
  obtain ⟨p,v,l,_,e⟩ := graph.pair (bank L 22)
  let w : World := ⟨v,{p.val},by simpa using l,{0},bank L 22⟩
  let ρ : Valuation := fun _ => Order.succ (Inc o v)
  have loss : Lose o ρ w := fun _ _ => Order.lt_succ _
  have pay : Pay w (bank L 22) := ⟨_,Finset.mem_singleton_self _,e⟩
  obtain ⟨u,_,r,h,j⟩ := Conflict.negative loss (Conflict.problem_size.trans_le d)
    (k := 21) (by rw [Conflict.problem_size]; decide) pay
  have d1 : 9 ≤ L := by omega
  have d2 : 10 ≤ L := by omega
  have e1 : 9 < 21 := by decide
  have e2 : 10 < 21 := by decide
  exact ⟨ρ,u,r.lose,r.paid,fun _ a => ⟨safe_single.closed r.lose r.paid d1 e1 a,
    safe_omega.closed r.lose r.paid d2 e2 a,
    (safe_duo (by decide) (by decide) (by decide) (by decide)).closed r.lose r.paid d2 e2 a⟩,h,j⟩

#print axioms R5KFairFamilies.single_paid
#print axioms R5KFairFamilies.contrast
#print axioms R5KFairFamilies.double_exit
#print axioms movable_family
#print axioms actual_move
#print axioms trace_sep
#print axioms trace_collect
#print axioms Safe.paid
#print axioms double_paid
#print axioms safe_restricted
#print axioms Conflict.source_forces_test
#print axioms Conflict.paid_exit
#print axioms contrast
#print axioms analyse
#print axioms script
end R5KFairParameters
