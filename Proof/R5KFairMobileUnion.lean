import R5KFairMobileUnionCommon
import R5KFairMobileUnionTrim
set_option autoImplicit false
noncomputable section
namespace R5KFairMobileUnion
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobile
open R5KLowerRestart.FairRun (X graph)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairAudit R5KFairSimultaneous R5KFairSelect
open R5KWorlds (rank)
variable {α : Type} {w v u : World} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {i L m k n q : ℕ} {f g : X → X} {x : X} {A : N α} {σ : α → U} {τ : α → Obj}
  {a c : α} {F : Set Formula} {Γ : List (N α)} {s : Site} {r : List Bool}
variable {η : ℕ → U} {d : Tree F false true [goal Q]}
open R5KLowerRestart.FairRun (order)

/-- One fixed closed substitution is valid before the starting edge, price
and world are chosen. Its original proof history is rebuilt at each target. -/
structure Fixed (d : Tree F false true [goal Q]) (s : Site) (η : ℕ → U) : Prop where
  chosen : Chosen s η d [] init
  run : ∀ {o : OrderD} {ρ : Valuation} {i L m : ℕ} {v : World}, Same o ρ Q i L m v →
    d.height+1 < m → d.cuts < m → RecordAt o ρ Q i L v d s η ∧
      Gate o ρ Q i L v s η d [] init ∧ Limited d.cuts d.height η ∧
      (∀ j n, η j = extra n → value n < om ^ ((d.cuts+1 : ℕ) : Ordinal)) ∧
      (∀ (u : World) (δ : ℕ → Obj), AllLink (d.cuts+1) u η δ → δ = code η)

theorem fixed (d : Tree F false true [goal Q]) : ∃ s η, Fixed d s η := by
  obtain ⟨s,η,p⟩ := select d
  refine ⟨s,η,p,?_⟩
  intro o ρ i L m v j ht cut
  have a := j.run ht cut p.path
  have b := chosen_bound j cut p
  refine ⟨a,a.gate p,b,fun _ _ t => b.ordinal t,?_⟩
  rintro u δ ⟨board,h,g⟩
  exact funext fun i => rigid_slot (z := η i) h (g i) (.inl (b.short i))

theorem trimmed (d : Tree F false true [goal Q]) : ∃ e : Tree F false true [goal Q],
    e.height ≤ d.height ∧ e.cuts ≤ d.cuts ∧ nodes e ≤ nodes d ∧ Best e ∧ Trim e ∧
      ∃ s η, Fixed e s η := by
  obtain ⟨e,a,b,c,k,t⟩ := trim_tree d
  exact ⟨e,a,b,c,k,t,fixed e⟩

/-- A pivot can pay any finite stack one price lower. The full price
cannot be recovered there, even without a bound on the support. -/
theorem Floor.pivot (a : Floor o ρ (q+1) v) (j : Same o ρ Q i L m v)
    (room : bank L (fuel L m) ≤ q) (mem : x ∈ v.S) (e : Edge (q+1) x v.d.val) (n : ℕ) :
    ∃ u f, u.d.val = x ∧ u.A = v.A ∧ Pass o ρ v u q f ∧ Funds u q n ∧
      ¬Pay u (q+1) ∧ Same o ρ Q i L m u := by
  obtain ⟨w,f,k,r,eq,b,reg⟩ := reflect mem e q
  have ed : Edge (q+1) w.d.val v.d.val := by rwa [eq]
  obtain ⟨u,g,d,s,cash⟩ := R5KFairCompile.replicate ed (eq.trans_lt (v.below _ mem))
    (Nat.lt_succ_self q) reg (show Cash w [] from trivial) (n+1)
  rw [List.append_nil] at cash
  have stack : Funds u q n := cash
  have kg := chain k g le_rfl
  have p : Pass o ρ v u q f := ⟨reduceKeep kg (Nat.le_succ _),
    a.lose.down (d.le.trans r.lt.le) (s.trans b),stack.pay⟩
  refine ⟨u,f,(congrArg Subtype.val d).trans eq,s.trans b,p,stack,?_,j.move p room⟩
  intro h
  exact (d.trans_lt r.lt).not_ge (a.least u _ ⟨chain k g le_rfl,p.lose,h⟩)

structure Critical (o : OrderD) (Q : Declared.Order) (i L m : ℕ) (w v : World) : Prop where
  start : Started o Q i L (fuel L m) w v
  same : Same o (rank Q) Q i L m v
  floor : Floor o (rank Q) (R5KFairEscape.reserve L m) v
  reuse : ∀ {F : Set Formula} {d : Tree F false true [goal Q]} {s : Site} {η : ℕ → U},
    d.height+1 < m → d.cuts < m → ∀ {o' : OrderD} {ρ' : Valuation} {i' L' : ℕ} {a b : World},
      Visit body o' ρ' Q i' L' d initial a → History body o' ρ' Q i' L' b s (code η) d [] initial a →
      RecordAt o (rank Q) Q i L v d s η

theorem critical_edge (bud : R5KFairCompile.width Q m ≤ L) {p t : D} (l : p < t)
    (e : Edge (bank L (fuel L m + 9)) p.val t.val) :
    Inc o t < rank Q i ↔ ∃ v, Critical o Q i L m (single i p t l) v := by
  constructor
  · intro high
    obtain ⟨v,a,b,c⟩ := (floor_edge bud l e).mp high
    refine ⟨v,a,b,c,?_⟩
    intro F d s η ht cut o' ρ' i' L' a b' z h
    exact b.recycle_code ht cut z h
  rintro ⟨v,a⟩
  exact (same_edge bud l e).mpr ⟨v,a.start,a.same⟩

/-- A single rank and one world per eligible edge. Both the original
proof and a trimmed proof can be used at that world, with separate histories. -/
theorem spectrum (ac : Acc BTBMS.Std.lt tip) : Bare.pto Schema.KNamed < rho ac ∨
    ∃ (Q : Declared.Order) (i : ℕ), Bare.proves Schema.KNamed Q ∧ Inc (order ac) graph.a < Q.otp ∧
      Inc (order ac) graph.a = rank Q i ∧ ¬graph.Script (order ac) Q ∧ (∃ F, Essential Q F) ∧
      ∀ {m L}, R5KFairCompile.width Q m ≤ L → ∀ (p t : D) (l : p < t), t < graph.a →
        Edge (bank L (fuel L m + 9)) p.val t.val →
        ∃ v, Critical (order ac) Q i L m (single i p t l) v := by
  rcases R5KFairSelect.spectrum ac with b|⟨Q,i,p,h,r,s,_,f,_⟩
  · exact .inl b
  letI := order ac
  refine .inr ⟨Q,i,p,h,r,s,f,?_⟩
  intro m L bud x t l small e
  exact (critical_edge bud l e).mp (lt_of_lt_of_eq ((Ordinal.typein_lt_typein _).mpr small) r)
end R5KFairMobileUnion
