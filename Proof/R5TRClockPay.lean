import R5TRClockRows
import R5TRClockEvents

/-! Interface to the forest and propagation arguments. Both pools are
rows of already named tables. No minimum or recursion on the next grade
occurs in the premises. -/
set_option autoImplicit false
namespace R5TRClock
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local R5AdmissibleDomain
open OmegaY.PTO.Gap.SetTree (Term)
open OneY.PairPTO.ACA (lessIndex)
noncomputable section
variable {M : Model} {G : Ground M}

/-- One family of pools and a row-dependent comparison, with no
assumption that a pool is good. -/
structure Pools (G : Ground M) where
  carrier : M.F
  relation : M.F

def Pools.row (P : Pools G) (i : M.R) : Axis M :=
  ⟨G.edge P.carrier i, fun x y => G.edge P.relation i (G.pair x y)⟩

def Bad (G : Ground M) (A : Axis M) := ∃ q, Stream G A.has A.lt q

def Pools.bad (P : Pools G) (i : M.R) := Bad G (P.row i)

structure Passage (T : Rows G) where
  grade : M.N
  bottom : Pools G
  target : Pools G
  retained : M.F
  returns : M.F
  residual : M.F
  readback : ∀ q, T.Request q → bottom.bad q
  late : ∀ q, T.Request q → ∃ α, G.edge retained q α
  transfer : ∀ q α, T.Request q → G.edge retained q α → bottom.bad q → target.bad α
  locate : ∀ q α t, T.Request q → G.edge retained q α → (target.row α).has t →
    ∃ i, G.edge returns (G.col q i) t
  entrance : ∀ α t, (target.row α).has t →
    ∃ j, G.edge residual t (G.numeral j) ∧ ¬ M.pred lessIndex j grade
  strict : ∀ u t j, T.Offer u → G.edge returns u t → G.edge residual t (G.numeral j) →
    M.pred lessIndex j grade

variable {T : Rows G}

theorem Passage.empty (p : Passage T) {q α} (a : T.Request q)
    (e : G.edge p.retained q α) (t : M.R) : ¬(p.target.row α).has t := by
  intro h
  obtain ⟨i,l⟩ := p.locate _ _ _ a e h
  obtain ⟨j,r,k⟩ := p.entrance _ _ h
  exact k (p.strict _ _ _ (a.1.1 i) l r)

/-- The colour proof precedes all recursion involving that colour. -/
theorem pay (w : HasW G) (h : T.FiniteRows) (p : Passage T) : Paid T.colors := by
  refine ⟨T.colorsLow,h.linear,?_⟩
  by_contra bad
  obtain ⟨q,a⟩ := T.request w h bad
  obtain ⟨α,e⟩ := p.late _ a
  obtain ⟨d,b⟩ := p.transfer _ _ a e (p.readback _ a)
  exact p.empty a e _ (b.1 G.zero)

theorem oneGrade (sch : RealClock.Scheme G) (w : HasW G)
    {old names : Axis M} (a : Paid old) (n : Paid names)
    (h : T.FiniteRows) (p : Passage T) {rule : M.F → M.R → M.R → Prop}
    (d : Lower (M:=M) rule) :
    Paid (sum G old T.colors) ∧ Paid (schedule G old T.colors names) ∧
    ∃ F, Chart G (schedule G old T.colors names) rule F := by
  have b := pay w h p
  have s := schedulePaid G _ _ w n a b
  exact ⟨sumPaid G _ _ a b,s,s.recurse sch d⟩

/-- An external number of new grades. The invariant needs to be
preserved only after an actual chart. Each rule can name the earlier
charts as separate family parameters. -/
structure Stage (G : Ground M) where
  colors : Axis M
  tables : List M.F

def Stage.next (s : Stage G) (T : Rows G) (F : M.F) : Stage G :=
  ⟨sum G s.colors T.colors,F :: s.tables⟩

structure Plan (G : Ground M) where
  names : Axis M
  rows : ℕ → Stage G → Rows G
  rule : ℕ → Stage G → M.F → M.R → M.R → Prop

namespace Plan
variable (P : Plan G)

def clock (i : ℕ) (s : Stage G) := schedule G s.colors (P.rows i s).colors P.names

def Done (start : Stage G) : ℕ → Stage G → Prop :=
  Nat.rec (motive:=fun _ => Stage G → Prop) (fun s => s = start)
    (fun i prev s => ∃ u F, prev u ∧ Chart G (P.clock i u) (P.rule i u) F ∧
      s = u.next (P.rows i u) F)

theorem length {start s : Stage G} {n : ℕ} (a : P.Done start n s) :
    s.tables.length = start.tables.length + n := by
  induction n generalizing s with
  | zero => change s = start at a; rw [a,Nat.add_zero]
  | succ i ih =>
    obtain ⟨u,F,h,_,rfl⟩ := a
    exact congrArg Nat.succ (ih h)

theorem through (sch : RealClock.Scheme G) (w : HasW G) (n : ℕ) (start : Stage G)
    (names : Paid P.names) (base : Paid start.colors)
    (step : ∀ i, i < n → ∀ s, P.Done start i s → Paid s.colors →
      (P.rows i s).FiniteRows ∧ Nonempty (Passage (P.rows i s)) ∧ Lower (M:=M) (P.rule i s)) :
    ∃ s, P.Done start n s ∧ Paid s.colors := by
  induction n with
  | zero => exact ⟨start,rfl,base⟩
  | succ i ih =>
    obtain ⟨s,d,a⟩ := ih fun j l => step j (Nat.lt_succ_of_lt l)
    obtain ⟨h,⟨p⟩,r⟩ := step i (Nat.lt_succ_self _) s d a
    obtain ⟨b,_,F,c⟩ := oneGrade sch w a names h p r
    refine ⟨s.next (P.rows i s) F,?_,b⟩
    exact ⟨s,F,d,c,rfl⟩

end Plan
end
end R5TRClock
