import R5KFairOrdinary

/-! 局部方案的等价失败条件与普通全域的逐源判据。 -/
set_option autoImplicit false
noncomputable section
namespace R5KFairOrdinary
open Ordinal OmegaY.PTO Gap Thin OneY.PairPTO
open R5KLowerRestart.FairRun (graph)
open R5KLowerGap (tip fourth)
open R5KFullRoute
open R5KGraphCeiling (Tested Check check_iff)
open R5TRExtraComplete (globalWO)

theorem mass_lt : M < ceiling o := (lt_add_iff_pos_right _).mpr omega0_pos

/-- K 的 ε 闭包消去了 A、A+1、A+ω 三个不同的门槛之间的差异。 -/
theorem tested_iff : Tested ↔ A < κ := by
  rw [R5KGraphCeiling.tested_iff o]
  letI := o
  constructor
  · intro l
    exact (typein_lt_type _ graph.a).trans (mass_lt.trans l)
  intro l
  have u : omega0 < A := R5KBandsAudit.large.trans ((R5KGraphCeiling.first o).trans
    ((R5KGraphCeiling.below o 0).trans (R5KGraphCeiling.strict o)))
  have p := isPrincipal_add_omega0_opow (epsilonAbove A)
  rw [epsilonAbove_fixed] at p
  rw [(R5KGraphCeiling.gaps o).2.2.2]
  exact (p (epsilonAbove_lt _) (u.trans (epsilonAbove_lt _))).trans (R5KClosure.jump l)

theorem atA : Tested ↔ ∃ Q : Declared.Order, SourceTree Q ∧ Q.otp = A ∧ Handles Q ∧
    ¬graph.Script o Q := by
  letI := o
  rw [tested_iff]
  constructor
  · intro h
    obtain ⟨Q,s,g,e⟩ := joint.mpr ⟨h,(typein_lt_type _ graph.a).le⟩
    exact ⟨Q,s,e,g,fun b => (R5KGraphCeiling.strict o).not_ge (e.ge.trans (R5KGraphCeiling.script b).le)⟩
  rintro ⟨Q,s,e,_⟩
  exact source_iff.mp ⟨Q,s,e⟩

theorem all_iff : (∀ Q, SourceTree Q → Handles Q) ↔ κ ≤ A := by
  letI := o
  constructor
  · intro h
    by_contra! l
    have h₁ : κ ≤ M := Bare.pto_le fun Q p => (R5KFullRoute.exact o).mp (h Q (source p))
    exact ((R5KGraphCeiling.tested_iff o).mp (tested_iff.mpr l)).not_ge
      (h₁.trans mass_lt.le)
  intro l Q t
  exact (R5KFullRoute.exact o).mpr ((Bare.otp_le t.1).trans (l.trans (typein_lt_type _ graph.a).le))

theorem hosted_iff_all : (∀ Q, SourceTree Q → R5KBandsIterate.Hosted Q) ↔ κ ≤ A := by
  constructor
  · exact fun h => Bare.pto_le fun Q p => ((R5KBandsIterate.iff_hosted o).mp (h Q (source p))).le
  intro h Q t
  exact (R5KBandsIterate.iff_hosted o).mpr ((source_iff.mp ⟨Q,t,rfl⟩).trans_le h)

theorem erase_iff_all : (∀ Q, SourceTree Q → ∃ n, Erase Q n) ↔ κ ≤ A := by
  constructor
  · intro h
    by_contra! l
    obtain ⟨Q,c⟩ := at_failure o ((R5KGraphCeiling.tested_iff o).mp (tested_iff.mpr l))
    obtain ⟨n,b⟩ := h Q c.tree
    exact c.failure n b
  intro l Q t
  exact ⟨0,(erase_iff o t.1).mpr (by simpa using (R5KFullRoute.exact o).mp (all_iff.mpr l Q t))⟩

theorem strict_of_all (h : ∀ Q, SourceTree Q → ∃ n, Erase Q n) :
    κ ≤ A ∧ κ < M ∧ κ + omega0 ≤ ρ cut.val ∧ κ < ρ tip ∧ κ < B := by
  letI := o
  have k := erase_iff_all.mp h
  have t : κ < M := k.trans_lt (typein_lt_type _ graph.a)
  obtain ⟨_,b,e,c,d,f⟩ := addresses
  have m : M + omega0 ≤ ρ cut.val := b.trans_eq e
  have p := (t.trans_le le_self_add).trans (m.trans_lt c)
  exact ⟨k,t,(add_le_add t.le le_rfl).trans m,p,p.trans (d.trans f)⟩

abbrev seed (m : ℕ) : BTBMS.Std := ⟨BTBMS.seed m,.seed m⟩
abbrev below (m : ℕ) := Subrel BTBMS.Std.lt (fun x => BTBMS.Std.lt x (seed m))

/-- 先固定一个种子，再对每个真源给每行一个有限候选集，最后任取有限多行做保序检验。 -/
theorem seed_iff (m : ℕ) : (∀ Q, SourceTree Q → Check (Prior Q) (below m)) ↔ κ ≤ ρ (seed m) := by
  letI := globalWO
  constructor
  · intro h
    apply Bare.pto_le
    intro Q p
    letI := Q.wo
    exact ((check_iff.mp (h Q (source p))).trans_eq (type_subrel _ _))
  intro h Q t
  letI := Q.wo
  exact check_iff.mpr ((Bare.otp_le t.1).trans (h.trans_eq (type_subrel _ _).symm))

theorem strict_iff : κ < B ↔ ∃ m : ℕ, 4 ≤ m ∧ ∀ Q, SourceTree Q → Check (Prior Q) (below m) := by
  letI := globalWO
  constructor
  · intro h
    obtain ⟨x,e⟩ := typein_surj BTBMS.Std.lt h
    obtain ⟨n,b⟩ := R5AdmissibleDomain.cofinal x
    have lt : BTBMS.Std.lt x (seed (n+4)) := b.trans (R5AdmissibleDomain.seed_strict (by omega : n < n+4))
    exact ⟨n+4,by omega,(seed_iff _).mpr (e.ge.trans ((typein_lt_typein _).mpr lt).le)⟩
  rintro ⟨m,_,s⟩
  exact ((seed_iff m).mp s).trans_lt (typein_lt_type _ _)

/-- 全域严格下界失败恰当每个较大种子的整个严格初段都有等型真源。 -/
theorem failure_iff : B ≤ κ ↔ ∀ m : ℕ, 4 ≤ m → ∃ Q : Declared.Order, SourceTree Q ∧
    Nonempty (Prior Q ≃r below m) ∧ ¬Handles Q ∧ (∀ n, ¬Erase Q n) ∧
    ∃ P, Slice Q P ∧ Critical o P := by
  letI := globalWO
  constructor
  · intro h m hm
    have l : ρ (seed m) < κ := (typein_lt_type _ _).trans_le h
    obtain ⟨Q,t,e⟩ := source_iff.mpr l
    letI := Q.wo
    obtain ⟨_,b,g,c,d,_⟩ := addresses
    have f : ρ fourth ≤ ρ (seed m) := (typein_le_typein _).mpr (R5AdmissibleDomain.seed_strict.monotone hm).not_gt
    have u : ceiling o < Q.otp := ((b.trans_eq g).trans_lt (c.trans d)).trans_le (f.trans_eq e.symm)
    obtain ⟨P,s,z⟩ := slice t.1 u
    exact ⟨Q,t,type_eq.mp (e.trans (type_subrel _ _).symm),
      fun a => (mass_lt.trans u).not_ge ((R5KFullRoute.exact o).mp a),
      fun n a => u.not_ge ((finite_iff o t.1).mp ⟨n,a⟩).le,P,s,critical s.2.1 z⟩
  intro bad
  apply le_of_not_gt
  intro h
  obtain ⟨m,l,u⟩ := strict_iff.mp h
  obtain ⟨Q,t,i,_⟩ := bad m l
  letI := Q.wo
  have e : Q.otp = ρ (seed m) := (type_eq.mpr i).trans (type_subrel _ _)
  exact ((seed_iff _).mp u).not_gt (source_iff.mp ⟨Q,t,e⟩)

#print axioms atA
#print axioms all_iff
#print axioms erase_iff_all
#print axioms strict_of_all
#print axioms strict_iff
#print axioms failure_iff
end R5KFairOrdinary
