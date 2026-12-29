import R5KBandsIterateCompact
import R5TRExtraComplete

/-! 普通全域良序给出的实际永久名序，以下不再假设 OrderD。 -/
set_option autoImplicit false
noncomputable section
namespace R5KBandsIterate
open R5KLowerRestart R5KLowerRestart.FairRun OmegaY.PTO Gap R5KFullRoute Ordinal
open R5KIndexedHost (RealSource)
open R5KLowerGap (tip)
open R5TRExtraComplete (globalWO)
open OneY.PairPTO.Calibration OneY.PairPTO.ACA Second

abbrev ord : OrderD := order (globalWO.wf.apply tip)
abbrev Θ := threshold ord
abbrev A := cutRank ord
abbrev M := mass ord

theorem spread (o : OrderD) (x : O) (m : omega0 ≤ x) :
    envelope x < tier 1 x ∧ tier 1 x < reach x ∧ reach x < high 0 x ∧ high 0 x < cap x ∧
    (x < threshold o → cap x ≤ threshold o) ∧ (x < cutRank o → cap x ≤ cutRank o) :=
  ⟨improves m,bigger _ _,reach_lt x,high_lt _ _,cap_le o,cap_cut o⟩

theorem positions : limit omegaType < bound ∧ bound < envelope omegaType ∧
    envelope omegaType < reach omegaType ∧ reach omegaType < cap omegaType ∧
    cap omegaType ≤ Θ ∧ Θ < limit Θ ∧ limit Θ < envelope Θ ∧ envelope Θ < reach Θ ∧
    reach Θ < cap Θ ∧ cap Θ ≤ A ∧ M = A + 1 := by
  have i : omegaType < Θ := (R5KGraphCeiling.first ord).trans (R5KGraphCeiling.below ord _)
  have a := spread ord _ R5KBandsAudit.large.le
  have b := spread ord _ (R5KBandsAudit.large.trans i).le
  have z : limit omegaType < bound := Ordinal.lt_iSup_iff.mpr ⟨2,phase_grows 0 _⟩
  exact ⟨z,(extend ord).1,a.1.trans a.2.1,a.2.2.1.trans a.2.2.2.1,a.2.2.2.2.1 i,
    phase_grows 0 _,phase_under 0 _,b.1.trans b.2.1,b.2.2.1.trans b.2.2.2.1,
    b.2.2.2.2.2 (R5KGraphCeiling.strict ord),R5KGraphCeiling.mass_eq ord⟩

theorem ordinary :
    letI := globalWO
    M + omega0 < typein BTBMS.Std.lt tip ∧ typein BTBMS.Std.lt tip < type BTBMS.Std.lt := by
  letI := globalWO
  obtain ⟨b,c⟩ := margin (globalWO.wf.apply tip) FairRun.route ord
  exact ⟨(b.trans_lt c).trans_eq (R5KLowerGap.rank_eq globalWO),typein_lt_type _ _⟩

theorem actualGame (Q : Declared.Order) :
    (Handles Q ↔ Q.otp ≤ M) ∧ (Hosted Q ↔ Q.otp < A) ∧
    (Q.otp ≤ cap Θ + 1 → Handles Q ∧ R5KBandsAudit.Named ord Q) ∧
    (Q.otp < cap Θ → Hosted Q) := by
  have h := cap_cut ord (R5KGraphCeiling.strict ord)
  refine ⟨R5KFullRoute.exact ord,iff_hosted ord,?_,fun b => hosted ord (b.trans_le h)⟩
  intro l
  have p := (R5KFullRoute.exact ord).mpr (l.trans ((Order.succ_le_succ h).trans_eq
    (R5KGraphCeiling.mass_eq ord).symm))
  exact ⟨p,R5KBandsAudit.named ord p⟩

theorem spectrum (x : O) :
    ((∃ Q : Declared.Order, Q.otp = x ∧ RealSource Q ∧ Handles Q) ↔ x < κ ∧ x ≤ M) ∧
    ((∃ Q : Declared.Order, Q.otp = x ∧ RealSource Q ∧ Hosted Q) ↔ x < min κ A) ∧
    (omegaType ≤ x → x < limit omegaType →
      ∃ Q, Q.otp = x ∧ RealSource Q ∧ R5KBandsAudit.Witness Q ∧ Hosted Q) := by
  refine ⟨exactHandles ord,precise ord,?_⟩
  intro l h
  obtain ⟨Q,e,r,w,a⟩ := actualInterval l h
  exact ⟨Q,e,r,w,a ord⟩

theorem classification :
    (κ ≤ A ↔ ∀ Q, RealSource Q → Hosted Q) ∧
    (κ ≤ A ↔ ∀ Q, RealSource Q → Handles Q) ∧
    (κ ≤ A ↔ ∀ Q, RealSource Q → ∃ n, Erase Q n) ∧
    (A < κ ↔ limit A ≤ κ) ∧ (κ ≤ A ∨ M + omega0 < κ) := compare ord

theorem reflectedPTO :
    woPTO aca₀ (R5BhoPto.extended programs) = min κ A ∧
    woPTO strongBase (R5BhoPto.extended programs) = min κ A ∧
    (woPTO aca₀ (R5BhoPto.extended programs) = κ ↔ ∀ Q, RealSource Q → Handles Q) := by
  obtain ⟨u,v⟩ := exactPTO ord
  exact ⟨u,v,by rw [u,combined,min_eq_left_iff]; exact classification.2.1⟩

theorem alternative :
    (∀ Q, RealSource Q → Hosted Q ∧ Handles Q) ∨
    (M + omega0 < cross A ∧ cross A < limit A ∧ limit A ≤ κ ∧
      ∃ T : Presentation, NoSearch T.index ∧ RealSource (Declared.ofFull T) ∧ cross A < T.otp ∧
        T.otp < κ ∧ ∀ y ≤ cross A, ∃ Q, Slice (Declared.ofFull T) Q ∧ RealSource Q ∧ Q.otp = y ∧
          (Hosted Q ↔ y < A) ∧ (Handles Q ↔ y ≤ M) ∧
          ((∃ n, Erase Q n) ↔ y < M + omega0) ∧ (Θ ≤ y → ¬graph.Script ord Q)) := by
  rcases le_or_gt κ A with h|h
  · exact .inl fun Q p => ⟨classification.1.mp h Q p,classification.2.1.mp h Q p⟩
  exact .inr ⟨ceiling_gap ord,limit_above _,(limitK _).mp h,failureCover ord h (limit_above _)⟩
end R5KBandsIterate
