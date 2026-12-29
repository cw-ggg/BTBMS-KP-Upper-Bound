import R5KBandsIteratePlace
import R5BhoPtoFamily

/-! 原 K 真源、反射句扩张和可反复安放的全谱。 -/
set_option autoImplicit false
noncomputable section
namespace R5KBandsIterate
open R5KLowerRestart R5KLowerRestart.FairRun OmegaY.PTO Gap R5KFullRoute Ordinal
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Second
open R5KIndexedHost (RealSource exactSource)
open R5BhoPto (extended sources family allBands)
variable {ξ γ : O} {Q : Declared.Order}

abbrev programs : Set Presentation := {A | ∃ Q : Declared.Order,
  RealSource Q ∧ Hosted Q ∧ A = Q.full}

abbrev combined (o : OrderD) := min κ (cutRank o)

theorem paddedK (p : provable Q) : Q.full.otp < κ := by
  have hi := R5KClosure.strict_spectrum p
  have l : omega0 < κ := R5KIndexedHost.omegaLt.trans R5KIndexedHost.belowK
  have a : Q.otp < κ := (epsilonAbove_lt _).trans hi
  let b := epsilonAbove (max omega0 Q.otp)
  have u : b < κ := R5KClosure.jump (max_lt l a)
  have pr := isPrincipal_add_omega0_opow b
  rw [show omega0 ^ b = b from epsilonAbove_fixed _] at pr
  obtain ⟨s,t⟩ := max_lt_iff.mp (epsilonAbove_lt (max omega0 Q.otp))
  exact (R5KFairLevels.padding Q).trans_lt ((pr s t).trans u)

theorem sourceBelow (o : OrderD) {A : Presentation} (h : A ∈ sources programs) :
    A.otp < combined o := by
  rcases h with e|⟨Q,p,t,rfl⟩
  · rw [e,R5KZero.exact_type]; exact lt_min R5KStrictFinal.strict (start o)
  have l := (R5KIndexedHost.omegaLt.trans R5KIndexedHost.belowOmega).trans (start o)
  exact lt_min (paddedK p.1) ((R5KFairLevels.padding Q).trans_lt (add o l ((iff_hosted o).mp t)))

theorem eps (o : OrderD) (l : ξ < combined o) : epsilonAbove ξ < combined o := by
  obtain ⟨k,c⟩ := lt_min_iff.mp l
  have b := closed o c (bot_le.trans_lt c : 0 < cutRank o)
  change tower 0 ξ < cutRank o at b
  rw [zero] at b
  exact lt_min (R5KClosure.jump k) b

theorem precise (o : OrderD) : (∃ Q : Declared.Order, Q.otp = ξ ∧ RealSource Q ∧ Hosted Q) ↔
    ξ < combined o := by
  constructor
  · rintro ⟨Q,rfl,p,h⟩
    exact lt_min (Q.bound.trans_lt (paddedK p.1)) ((iff_hosted o).mp h)
  intro h
  obtain ⟨k,c⟩ := lt_min_iff.mp h
  obtain ⟨Q,e,p⟩ := exactSource k
  exact ⟨Q,e,p,hosted o (e.trans_lt c)⟩

theorem exactPTO (o : OrderD) :
    woPTO aca₀ (extended programs) = combined o ∧
    woPTO strongBase (extended programs) = combined o := by
  rw [(family programs).1,(family programs).2,and_self]
  refine le_antisymm (Ordinal.iSup_le fun A => (eps o (sourceBelow o A.property)).le) ?_
  apply le_of_forall_lt
  intro x l
  obtain ⟨Q,e,p,h⟩ := (precise o).mpr l
  let A : sources programs := ⟨Q.full,Set.mem_insert_of_mem _ ⟨Q,p,h,rfl⟩⟩
  exact (e.ge.trans Q.bound).trans_lt ((epsilonAbove_lt _).trans_le
    (Ordinal.le_iSup (fun B : sources programs => epsilonAbove B.val.otp) A))

theorem per_proof {A : Presentation} (d : Proven aca₀ (extended programs) A) (o : OrderD) :
    A.otp < combined o ∧ Hosted (Declared.ofFull A) := by
  obtain ⟨B,p,l⟩ := R5BhoPto.per_proof programs d
  have u := l.trans_lt (eps o (sourceBelow o p))
  exact ⟨u,hosted o ((R5KStrictAudit.full_eq A).trans_lt (lt_min_iff.mp u).2)⟩

theorem finiteK (n : ℕ) :
    ∃ Q : Declared.Order, Q.otp = epsilonAbove^[n] omegaType ∧ RealSource Q ∧ Handles Q ∧
      ∀ _ : OrderD, Hosted Q := by
  obtain ⟨Q,e,p⟩ := exactSource (R5KClosure.iterate R5KStrictFinal.strict n)
  have l : epsilonAbove^[n] omegaType ≤ Gap.Original.nextLimit omegaType :=
    Ordinal.le_iSup _ n
  have b : Gap.Original.nextLimit omegaType < cross omegaType := by
    rw [← OrdinalBridge.level_one,← finite]
    exact (index _) ((natCast_lt_omega0 1).trans (R5KIndexedHost.omegaLt.trans
      R5KIndexedHost.belowOmega))
  have u := e.le.trans (l.trans (b.trans (limit_above _)).le)
  exact ⟨Q,e,p,handles u,actual u⟩

theorem bridge (o : OrderD) :
    woPTO aca₀ {allBands} = epsilonAbove omegaType ∧
    woPTO strongBase {allBands} = epsilonAbove omegaType ∧
    epsilonAbove omegaType < Gap.Original.nextLimit omegaType ∧
    Gap.Original.nextLimit omegaType ≤ combined o ∧
    Gap.Original.nextLimit omegaType < cutRank o := by
  have h := (window o).1.trans ((window o).2.1.trans (window o).2.2.1)
  exact ⟨R5BhoPto.both.1,R5BhoPto.both.2,Ordinal.lt_iSup_iff.mpr ⟨2,epsilonAbove_lt _⟩,
    le_min ((R5KClosure.next_iff _).mp R5KStrictFinal.strict) h.le,h⟩
end R5KBandsIterate
