import R5KFairOrdinarySource

/-! 等秩标准地址、真源的严格谱与同一公平图。 -/
set_option autoImplicit false
noncomputable section
namespace R5KFairOrdinary
open Ordinal OmegaY.PTO Gap
open R5KFullRoute hiding bound
open R5KLowerRestart.FairRun (graph)
open R5KFairCompile (Inc)
open R5TRExtraComplete (globalWO)
open R5KBandsIterate (Hosted bound limit cross)

theorem local_chain : H < cross W ∧ cross W < limit W ∧ limit W < R5KGraphCeiling.floor o 5 ∧
    limit W < bound ∧ bound ≤ Θ ∧ Θ < limit Θ ∧ limit Θ < A ∧ A < M ∧ M < ρ cut.val := by
  obtain ⟨a,b,_,_⟩ := R5KBandsIterate.window o
  obtain ⟨c,_,u,v,w⟩ := R5KBandsIterate.passage o
  obtain ⟨_,k,e,_⟩ := addresses
  have l := (R5KBandsIterate.growth (limit W) (limit W)).trans (R5KBandsIterate.limit_above (limit W))
  exact ⟨a,b,c,Ordinal.lt_iSup_iff.mpr ⟨2,l⟩,R5KBandsIterate.bound_le o,u,v,w,
    mass_lt.trans_le (k.trans_eq e)⟩

theorem mass_cut : M < ρ cut.val := local_chain.2.2.2.2.2.2.2.2

/-- 等秩嵌入仅按序型选取，不要求保留物理活动标签。 -/
theorem names : ∃ f : PrincipalSeg ((· < ·) : D → D → Prop) BTBMS.Std.lt,
    (∀ x, ρ (f x) = Inc o x) ∧ ρ (f graph.a) = A ∧ ρ f.top = M ∧
    BTBMS.Std.lt f.top cut.val := by
  letI := globalWO
  letI := o
  have u : M < B := mass_cut.trans (typein_lt_type _ _)
  obtain ⟨f⟩ := type_lt_iff.mp u
  let i : InitialSeg ((· < ·) : D → D → Prop) BTBMS.Std.lt :=
    ⟨f.toRelEmbedding,fun _ _ => f.mem_range_of_rel⟩
  exact ⟨f,fun x => typein_apply i x,typein_apply i graph.a,
    typein_top f,(typein_lt_typein _).mp ((typein_top f).trans_lt mass_cut)⟩

/-- 任何真源的实际原域秩小于 κ，反向也覆盖整个严格前段。 -/
theorem address_iff (x : BTBMS.Std) : ρ x = κ ↔
    (∀ y : BTBMS.Std, BTBMS.Std.lt y x ↔ ∃ Q : Declared.Order, SourceTree Q ∧ Q.otp = ρ y) := by
  letI := globalWO
  constructor
  · intro e y
    rw [source_iff,← e,typein_lt_typein]
  intro h
  refine le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_)
  · intro l
    obtain ⟨y,e⟩ := typein_surj BTBMS.Std.lt (l.trans (typein_lt_type _ _))
    exact e.not_lt (source_iff.mp ((h y).mp ((typein_lt_typein _).mp (e.trans_lt l))))
  intro l
  exact (irrefl x) ((h x).mpr (source_iff.mpr l))

theorem k_address : κ < B ↔ ∃! x : BTBMS.Std, ρ x = κ := by
  letI := globalWO
  constructor
  · intro h
    obtain ⟨x,e⟩ := typein_surj BTBMS.Std.lt h
    exact ⟨x,e,fun y t => (typein_inj _).mp (t.trans e.symm)⟩
  rintro ⟨x,e,_⟩
  exact e.symm.trans_lt (typein_lt_type _ _)

#print axioms names
#print axioms k_address
#print axioms address_iff
end R5KFairOrdinary
