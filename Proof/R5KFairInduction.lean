import R5KFairInductionGuard

/-! A single source formula for all widths and payments. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairInduction
open R5KFairCompile hiding member
open Function R5KLogic R5KLowerGap R5KFairAxioms
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KLowerRestart.FairRun (X graph)
variable {w v : World} {o : OrderD} {ρ : Valuation} {k L i : ℕ} {τ : ℕ → Obj}
  {Q : Declared.Order} {F : Set Formula} {q : Formula} {x : Obj}

/-- Arbitrarily much room at each meaningful width. The formula stays fixed. -/
def Persistent (o : OrderD) (Q : Declared.Order) (p : Formula) :=
  ∀ L, 5 ≤ L → size p ≤ L → ∀ k, ∃ ρ i w τ, Core body o ρ Q i L w ∧
    Pay w (bank L k) ∧ Ready w τ ∧ Deny o ρ w τ p

def Rich (o : OrderD) (Q : Declared.Order) (p : Formula) (L : ℕ) :=
  ∃ ρ i w τ, Core body o ρ Q i L w ∧ Pay w (bank L (L+1)) ∧ Ready w τ ∧ Deny o ρ w τ p

theorem one_formula (fin : F.Finite) {n : ℕ} (a : ∀ L ≥ n, Remainder o Q F L) :
    ∃ p ∈ F, Residual p ∧ Persistent o Q p := by
  classical
  have common : ∃ p ∈ F, Residual p ∧ ∀ M, ∃ L ≥ M, Rich o Q p L := by
    by_contra! bad
    have cap (p : Formula) : ∃ M, p ∈ F → Residual p → ∀ L ≥ M, ¬Rich o Q p L := by
      by_cases h : p ∈ F ∧ Residual p
      · obtain ⟨M,t⟩ := bad p h.1 h.2
        exact ⟨M,fun _ _ => t⟩
      exact ⟨0,fun i j => (h ⟨i,j⟩).elim⟩
    choose M b using cap
    obtain ⟨ρ,i,w,p,τ,z,t,j,_,r,_,u,h,_⟩ := a (max n (fin.toFinset.sup M)) (le_max_left ..)
    exact b p j r _ ((Finset.le_sup (f := M) (by simpa using j)).trans (le_max_right ..))
      ⟨ρ,i,w,τ,z,t,u,h⟩
  obtain ⟨p,j,r,t⟩ := common
  refine ⟨p,j,r,fun L len _ k => ?_⟩
  obtain ⟨U,l,ρ,i,w,τ,c,b,u,h⟩ := t (max L k)
  exact ⟨ρ,i,w,τ,⟨c.lose,len,c.num,c.bad⟩,b.lower (by unfold bank; omega),u,h⟩

/-- A single accessible counterexample would already rule out Failure. -/
def Detectable (q : Formula) := ∀ {w : World} {τ : ℕ → Obj}, Ready w τ →
  (∃ x, Avail w x ∧ Bad τ q x) → ∃ x, Avail w x ∧ Bad τ q x ∧ Acc member x

theorem Failure.hidden (h : Failure w τ q) : ¬Detectable q := by
  intro d
  obtain ⟨_,u,b,a⟩ := d h.ready h.some
  exact h.noAcc u b a

def LocalGap (o : OrderD) (Q : Declared.Order) (q : Formula) :=
  ∀ L, 5 ≤ L → size (Schema.foundation q) ≤ L → ∀ k, size (Schema.foundation q) < k →
  ∃ ρ i w τ, Core body o ρ Q i L w ∧ Pay w (bank L k) ∧ Failure w τ q ∧
    Deny o ρ w τ (Schema.foundation q) ∧ Trace body o ρ L k w (tr τ true (Schema.foundation q))

theorem Persistent.bounded (u : Persistent o Q (Schema.foundation q)) (m : Matrix true q)
    (fr : ¬q.free false 1) : LocalGap o Q q ∧ ¬Detectable q := by
  have gap : LocalGap o Q q := by
    intro L len d k b
    obtain ⟨ρ,i,_,_,z,p,a,h⟩ := u L len d (k+2)
    exact ⟨ρ,i,localize a m fr z p d b h⟩
  refine ⟨gap,?_⟩
  let L := max 5 (size (Schema.foundation q))
  obtain ⟨_,_,_,_,_,_,f,_⟩ := gap L (le_max_left ..) (le_max_right ..) (L+1)
    (Nat.lt_succ_of_le (le_max_right ..))
  exact f.hidden

def Long (o : OrderD) (Q : Declared.Order) (q : Formula) :=
  ∀ L, 5 ≤ L → size (Schema.foundation q) ≤ L → ∀ k n, ∃ ρ i, Walk o ρ Q i L k q n

inductive Remaining (o : OrderD) (Q : Declared.Order) : Formula → Prop where
  | collect {p : Formula} : Matrix true p → ¬p.free false 3 → ¬Capped p →
      Remaining o Q (Schema.collect p)
  | induction {p : Formula} : Matrix false p → ¬p.free false 1 → p.free false 0 →
      Long o Q p → (Matrix true p → LocalGap o Q p ∧ ¬Detectable p) →
      Remaining o Q (Schema.foundation p)

theorem sharpen (r : Residual q) (u : Persistent o Q q) : Remaining o Q q := by
  cases r with
  | @collect p m fr _ =>
    refine .collect m fr ?_
    intro cap
    let L := max 5 (size (Schema.collect p))
    obtain ⟨_,_,_,_,z,b,a,h⟩ := u L (le_max_left ..) (le_max_right ..) (L+1)
    exact trace_collect a m fr cap (track_source z b (le_max_right ..)
      (Nat.lt_succ_of_le (le_max_right ..)) a h)
  | @induction p m fr _ =>
    refine .induction m fr ?_ ?_ (fun b => u.bounded b fr)
    · by_contra no
      let L := max 5 (size (Schema.foundation p))
      obtain ⟨_,_,_,_,z,b,a,h⟩ := u L (le_max_left ..) (le_max_right ..) 7
      exact constant_closed a z b (le_max_right ..) fr no h
    intro L len d k n
    obtain ⟨ρ,i,_,_,z,b,a,h⟩ := u L len d (k+5*n+2)
    exact ⟨ρ,i,walk a z b d fr h⟩

inductive Covered : Formula → Prop where
  | guard {g p : Formula} : Matrix true g → Matrix false p → ¬(g.imp p).free false 1 →
      FiniteHeight g → Covered (Schema.foundation (g.imp p))
  | old {p : Formula} : Supported p → Covered p
  | cap {p : Formula} : Matrix true p → ¬p.free false 3 → Capped p → Covered (Schema.collect p)
  | vacuous {p : Formula} : Matrix false p → ¬p.free false 1 → ¬p.free false 0 →
      Covered (Schema.foundation p)
  | bounded {p : Formula} : Matrix true p → ¬p.free false 1 → Detectable p →
      Covered (Schema.foundation p)

theorem Covered.source (c : Covered q) : Source.Base q := by
  cases c with
  | guard m r f _ => exact .induction (.neg (.both (HeadBackground.weaken m) (.neg r))) f
  | old h => exact h.source
  | cap m f _ => exact .collect m f
  | vacuous m f _ => exact .induction m f
  | bounded m f _ => exact .induction (HeadBackground.weaken m) f

theorem Covered.excludes (c : Covered q) : ¬Persistent o Q q := by
  intro u
  let L := max 5 (size q)
  obtain ⟨_,_,_,_,z,p,a,h⟩ := u L (le_max_left ..) (le_max_right ..) (L+7)
  have t := track_source z p (p := q) (le_max_right ..) (by unfold L; omega) a h
  cases c with
  | @guard g r m _ fr short =>
    obtain ⟨n,e⟩ := short
    have len : 5 ≤ L := le_max_left ..
    have small : size (Schema.foundation (g.imp r)) ≤ L := le_max_right ..
    obtain ⟨_,_,_,_,c,b,ready,neg⟩ := u L len small (L+1+5*n+2)
    obtain ⟨_,_,_,z',pay,a',_,s⟩ := walk ready c b small fr neg
    rw [cost] at small
    exact e _ _ (path_of_spine m a' z' pay (by omega) s)
  | old r => exact r.excluded a t
  | cap m f cap => exact trace_collect a m f cap t
  | vacuous _ f unused =>
    exact constant_closed a z (p.lower (by unfold bank; omega)) (le_max_right ..) f unused h
  | bounded m f d => exact (u.bounded m f).2 d

theorem analyse (o : OrderD) {m : ℕ} (d : Tree F false true [goal Q]) (fin : F.Finite)
    (ht : d.height+1 < m) (cuts : d.cuts < m) :
    graph.Script o Q ∨ ∃ p ∈ F, Residual p ∧ Persistent o Q p ∧ ¬Covered p ∧ Remaining o Q p := by
  rcases R5KFairAxioms.analyse o d fin ht cuts with g|⟨_,_,a⟩
  · exact .inl g
  obtain ⟨p,j,r,u⟩ := one_formula fin a
  exact .inr ⟨p,j,r,u,fun c => c.excludes u,sharpen r u⟩

theorem script (o : OrderD) (d : Tree F false true [goal Q]) (fin : F.Finite)
    (c : ∀ p ∈ F, Covered p) : graph.Script o Q := by
  rcases analyse o d fin d.bounds.2.1 d.bounds.2.2 with g|⟨p,j,_,u,_⟩
  · exact g
  exact ((c p j).excludes u).elim

/-- p may use arbitrary first-order quantifiers and depend on the object. -/
theorem rank_covered (n : ℕ) (m : Matrix false q) (fr : ¬q.free false 1) :
    Covered (Schema.foundation ((rankTest n 0 2).imp q)) := by
  apply Covered.guard (rank_mat _ _ _ (by decide)) m _ (rank_finite _)
  simp [Formula.imp,Formula.free,fr,rank_fresh n 0 2 (by decide) (by decide)]

/-- A literal source leaf already exists over the legal singleton fragment. -/
theorem singleton : ({source} : Set Formula).Finite ∧ ({source} : Set Formula) ⊆ Source.theory ∧
    Prov {source} false true [tr (fun _ => false) true source] := by
  refine ⟨Set.finite_singleton _,?_,⟨.source _ (Set.mem_singleton _) legal ⟨_,rfl⟩⟩⟩
  rintro p (rfl : p = source); exact legal

/-- If the actual root tree cannot yield a script, this single instance,
when in F, suffices to realize the paid remainder for all large widths. -/
theorem tree_loop (o : OrderD) (d : Tree F false true [goal Q]) (j : source ∈ F) :
    graph.Script o Q ∨ ∀ L ≥ width Q d.budget,
      Remainder o Q F L ∧ ∃ ρ i w, Core body o ρ Q i L w ∧ Pay w (bank L (L+1)) ∧
        Deny o ρ w allZero source ∧ Trace body o ρ L (L+1) w (tr allZero true source) := by
  by_cases s : graph.Script o Q
  · exact .inl s
  right
  intro L b
  obtain ⟨ρ,i,_,z,p,_⟩ := (dichotomy body o (L+1+1) d d.bounds.2.1 d.bounds.2.2 b).resolve_left s
  obtain ⟨v,_,_,c,r,_,h,t,_⟩ := paid j z (Nat.succ_le_succ z.len) p
  exact ⟨remainder j z p,ρ,i,v,c,r,h,t⟩

#print axioms analyse
#print axioms tree_loop
#print axioms script
#print axioms concrete
#print axioms Failure.chain
end R5KFairInduction
