import R5KFairFamiliesBoundary
import R5KFairFamiliesExit
import R5KFairFamiliesSeparate

/-! One body for the actual origin and source leaf. Only collection or
induction can remain. Singleton images are included. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairFamilies
open R5KFairCompile Function R5KLogic R5KLowerGap R5KWorlds
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic
open R5KLowerRestart.FairRun (graph)

inductive Supported : Formula → Prop where
  | ext : Supported Small.extension.form
  | pair : Supported (.ex 2 Small.pairing.form)
  | union : Supported (.ex 1 Small.union.form)
  | separate {q} : Matrix true q → ¬q.free false 2 → Supported (.ex 2 (Source.sep q))
  | constant {i : ℕ} : i ≠ 0 → i ≠ 1 → i ≠ 3 → Supported (Schema.collect (.eq 1 i))
  | copy : Supported (Schema.collect (.eq 1 0))
  | gather : Supported (Schema.collect (bel 0 1))
  | singletons : Supported (Schema.collect single)
  | capped {q} : Matrix true q → ¬q.free false 3 → Capped q → Supported (Schema.collect q)

variable {Q : Declared.Order} {F : Set Formula} {w : World} {o : OrderD} {ρ : Valuation}
  {k L i m : ℕ} {τ : ℕ → Obj} {p : Formula}

theorem Supported.source (s : Supported p) : Source.Base p := by
  cases s with
  | ext => exact .ext
  | pair => exact .pair
  | union => exact .union
  | separate m f => exact .separate m f
  | constant _ _ h => exact .collect (.eq _ _) (by simp [Formula.free,Ne.symm h])
  | copy => exact .collect (.eq _ _) (by simp [Formula.free])
  | gather => exact .collect (.mem _ _) (by simp [Formula.free,bel])
  | singletons => exact single_source
  | capped m f _ => exact .collect m f

theorem Supported.excluded (s : Supported p) (a : Ready w τ) :
    ¬Trace body o ρ L k w (tr τ true p) := by
  cases s with
  | ext => exact trace_ext a
  | pair => exact trace_pair a
  | union => exact trace_union a
  | separate m f => exact trace_sep a m f
  | constant l d h => exact trace_collect a (.eq _ _) (by simp [Formula.free,Ne.symm h]) (cap_eq l d)
  | copy => exact trace_collect a (.eq _ _) (by simp [Formula.free]) cap_copy
  | gather => exact trace_collect a (.mem _ _) (by simp [Formula.free,bel]) cap_member
  | singletons => exact trace_single a
  | capped m f h => exact trace_collect a m f h

theorem Supported.closed (s : Supported p) (z : Core body o ρ Q i L w) (pay : Pay w (bank L k))
    (d : size p ≤ L) (b : size p < k) (a : Ready w τ) : ¬No body o ρ w (tr τ true p) :=
  fun h => s.excluded a (track_source z pay d b a h)

theorem singleton_closed (z : Core body o ρ Q i L w) (pay : Pay w (bank L 7))
    (d : 6 ≤ L) (a : Ready w τ) : ¬No body o ρ w (tr τ true singletonRequest) :=
  Supported.closed (.constant (i := 4) (by decide) (by decide) (by decide)) z pay d (by exact Nat.lt_succ_self 6) a

theorem rest_closed (z : Core body o ρ Q i L w) (pay : Pay w (bank L 6)) (a : Ready w τ) :
    ¬No body o ρ w (tr τ true R5KLowerGap.Names.takeRest) :=
  Supported.closed (.separate (.neg (.eq _ _)) R5KLowerGap.Names.fresh) z pay z.len (Nat.lt_succ_self 5) a

inductive Residual : Formula → Prop where
  | collect {q} : Matrix true q → ¬q.free false 3 → ¬Supported (Schema.collect q) →
      Residual (Schema.collect q)
  | induction {q} : Matrix false q → ¬q.free false 1 → ¬Supported (Schema.foundation q) →
      Residual (Schema.foundation q)

theorem classify (s : Source.Base p) (a : Ready w τ) (t : Trace body o ρ L k w (tr τ true p)) :
    Residual p := by
  have no : ¬Supported p := fun r => r.excluded a t
  cases s with
  | ext => exact (no .ext).elim
  | pair => exact (no .pair).elim
  | union => exact (no .union).elim
  | separate m f => exact (no (.separate m f)).elim
  | collect m f => exact .collect m f no
  | induction m f => exact .induction m f no

theorem atomic (h : Atomic body o Q F L) :
    ∃ ρ i w p τ, Core body o ρ Q i L w ∧ Pay w (bank L (L+1)) ∧
      p ∈ F ∧ Residual p ∧ Ready w τ ∧ Trace body o ρ L (L+1) w (tr τ true p) := by
  obtain ⟨ρ,i,w,A,z,pay,org,t⟩ := h
  obtain ⟨p,j,s,τ,a,rfl⟩ := from_origin org t
  exact ⟨ρ,i,w,p,τ,z,pay,j,classify s a t,a,t⟩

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
    (ht : d.height+1 < m) (cuts : d.cuts < m) (ok : ∀ p ∈ F, Supported p) : graph.Script o Q := by
  rcases analyse o d fin ht cuts with h|⟨n,_,r⟩
  · exact h
  obtain ⟨_,_,_,_,_,_,_,b,_,_,_,a,_,t⟩ := r n le_rfl
  exact ((ok _ b).excluded a t).elim

abbrev familyGame (o : OrderD) (d : 5 ≤ L) : graph.Public World o := publicGame body o d

theorem single_paid {τ : ℕ → Obj} (c : Core body o ρ Q i L w) (d : 9 ≤ L) (b : 10 ≤ k)
    (pay : Pay w (bank L (k+1))) (a : Ready w τ) :
    ∃ v g, Core body o ρ Q i L v ∧ Pay v (bank L k) ∧ Ready v (shift g ∘ τ) ∧
    Yes body o ρ v (tr (shift g ∘ τ) true (Schema.collect single)) ∧
    ¬No body o ρ v (tr (shift g ∘ τ) true (Schema.collect single)) := by
  obtain ⟨v,g,t,h⟩ := single_positive c.lose d b pay a
  have r := shift_ready a t.toKeep
  exact ⟨v,g,c.move t,t.paid,r,h,single_closed t.lose t.paid d b r⟩

theorem contrast (o : OrderD) (L : ℕ) (d : 10 ≤ L) :
    ∃ ρ v, Lose o ρ v ∧ Pay v (bank L 11) ∧
      (∀ σ, Ready v σ → ¬No body o ρ v (tr σ true (Schema.collect single))) ∧
      No body o ρ v (tr allZero true (Schema.collect withOmega)) ∧
      Trace body o ρ L 11 v (tr allZero true (Schema.collect withOmega)) := by
  obtain ⟨p,v,l,_,e⟩ := graph.pair (bank L 12)
  let w : World := ⟨v,{p.val},by simpa using l,{0},bank L 12⟩
  let ρ : Valuation := fun _ => Order.succ (Inc o v)
  have loss : Lose o ρ w := fun _ _ => Order.lt_succ _
  have pay : Pay w (bank L 12) := ⟨_,Finset.mem_singleton_self _,e⟩
  obtain ⟨u,_,r,h⟩ := double_negative loss d le_rfl pay
  refine ⟨ρ,u,r.lose,r.paid,fun _ => single_closed r.lose r.paid (by omega) (by decide),h,?_⟩
  have eq : (tr id true (Schema.collect withOmega)).map allZero =
      tr allZero true (Schema.collect withOmega) := by rw [tr_map,comp_id]
  rw [← eq] at h ⊢
  exact track _ r.lose r.paid d (Nat.lt_succ_self 10) (zero_ready u) h

#print axioms contrast
#print axioms double_exit
#print axioms single_paid
#print axioms trace_sep
#print axioms movable_family
#print axioms analyse
#print axioms script
end R5KFairFamilies
