import R5PosZetaEnum
/-! 普通全型对所有有限层全枚举及下一共同不动点严格封闭。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
namespace R5Pos.Zeta
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep
open scoped Ordinal
variable {x b y h : Expr} {c : Column} {n v i k : ℕ}
open OrdinalBridge.TbmsLower (phi phi_normal phi_pos_eq lower phi_one)
open OrdinalBridge.TbmsLower.Ladder (fixed_lower)

noncomputable def threshold (a : Ordinal.{0}) := Ordinal.nfpFamily (lower ω) (Order.succ a)

noncomputable def next (a : Ordinal.{0}) (m : ℕ) := Ordinal.nfp (phi m) (Order.succ a)

theorem next_le {a b : Ordinal.{0}} {m : ℕ} (l : a < b) (h : phi m b = b) : next a m ≤ b :=
  Ordinal.nfp_le_fp (phi_normal _).monotone (Order.succ_le_iff.mpr l) h.le

theorem next_mono (a : Ordinal.{0}) : Monotone (next a) := fun _ _ l =>
  next_le (Order.succ_le_iff.mp (Ordinal.le_nfp _ _))
    (fixed_lower (Ordinal.nfp_fp (phi_normal _) _) (Nat.cast_le.mpr l))

theorem threshold_fixed (a : Ordinal.{0}) (m : ℕ) : phi m (threshold a) = threshold a :=
  Ordinal.nfpFamily_fp (f:=lower ω) (i:=⟨_,Ordinal.natCast_lt_omega0 m⟩) (phi_normal _) _

theorem above (a : Ordinal.{0}) : a < threshold a := Order.succ_le_iff.mp (Ordinal.le_nfpFamily _ _)

theorem limit (a : Ordinal.{0}) : threshold a = ⨆ m : ℕ, next a m := by
  apply le_antisymm _ (Ordinal.iSup_le fun m => next_le (above a) (threshold_fixed _ _))
  apply Ordinal.nfpFamily_le_fp (fun i => (phi_normal _).monotone)
    ((Ordinal.le_nfp _ _).trans (Ordinal.le_iSup (next a) 0))
  intro i
  obtain ⟨m,e⟩ := Ordinal.lt_omega0.mp (show i.val < ω from i.property)
  change phi i.val (⨆ m : ℕ, next a m) ≤ _
  rw [e,(phi_normal _).map_iSup Ordinal.bddAbove_of_small]
  apply Ordinal.iSup_le
  intro j
  have h : phi m (next a (j+m)) = next a (j+m) :=
    fixed_lower (Ordinal.nfp_fp (phi_normal _) _) (Nat.cast_le.mpr (by omega))
  exact ((phi_normal _).monotone (next_mono a (Nat.le_add_right j m))).trans
    (h.le.trans (Ordinal.le_iSup _ _))

theorem bounded (w : GlobalWO) (n : ℕ) (z : BTBMS.Std) (e : enc z.val = base n)
    {a : Ordinal.{0}} (ha : a < rk w (point (n+2))) : threshold a ≤ rk w z := by
  rw [limit];apply Ordinal.iSup_le
  intro m
  obtain ⟨y,l,r,u⟩ := common w n z e m
  exact (next_le (ha.trans l) (fixed_lower u (Order.lt_succ (m : Ordinal.{0})).le)).trans r.le

theorem strict (w : GlobalWO) {a : Ordinal.{0}} (ha : a < B w) : threshold a < B w := by
  letI := w
  obtain ⟨n,h⟩ := large w ha
  have l : rk w (point (n+1)) < rk w (point (n+2)) :=
    (Ordinal.typein_lt_typein BTBMS.Std.lt).mpr (seed_strict (by omega : n+2<n+3))
  obtain ⟨z,g,t⟩ := (generated_iff _).mp (Iter.raised_guard n)
  exact (bounded w n ⟨z,g⟩ t (h.trans l)).trans_lt (Ordinal.typein_lt_type _ _)

theorem closed (w : GlobalWO) (m : ℕ) {a : Ordinal.{0}} (ha : a < B w) : phi m a < B w :=
  (((phi_normal _).strictMono (above a)).trans_eq (threshold_fixed _ _)).trans (strict w ha)

theorem fixed_B (w : GlobalWO) (m : ℕ) : phi m (B w) = B w := by
  letI := w
  have e : B w = ⨆ n : ℕ, rk w (point (n+1)) := by
    apply le_antisymm
    · apply le_of_forall_lt
      intro a ha
      obtain ⟨n,h⟩ := large w ha
      exact h.trans_le (Ordinal.le_iSup _ n)
    exact Ordinal.iSup_le (fun n => (Ordinal.typein_lt_type _ _).le)
  apply le_antisymm _ (phi_normal _).strictMono.le_apply
  conv => lhs;rhs; rw [e]
  rw [(phi_normal _).map_iSup Ordinal.bddAbove_of_small]
  exact Ordinal.iSup_le fun n => (closed w m (Ordinal.typein_lt_type _ _)).le

noncomputable def zeta := Ordinal.deriv Iter.eps

theorem phi_two : phi 2 = zeta := by
  have h := derivative 0
  rw [F,F,Nat.cast_zero,Nat.cast_succ,Nat.cast_zero,zero_add,phi_one,one_add_one_eq_two] at h
  exact h

theorem zeta_closed (w : GlobalWO) {a : Ordinal.{0}} (ha : a < B w) : zeta a < B w := by
  rw [←phi_two];exact closed w 2 ha

theorem zeta_fixed (w : GlobalWO) : zeta (B w) = B w := by
  rw [←phi_two];exact fixed_B w 2

theorem omega_value (w : GlobalWO) : B w ∈ Set.range (phi ω) := by
  rw [phi_pos_eq Ordinal.omega0_ne_zero,Ordinal.mem_range_derivFamily (f:=lower ω) (fun i => phi_normal i)]
  intro i
  obtain ⟨m,e⟩ := Ordinal.lt_omega0.mp (show i.val < ω from i.property)
  change phi i.val (B w) = _
  rw [e,fixed_B]

#print axioms strict
#print axioms closed
#print axioms zeta_closed
#print axioms zeta_fixed
#print axioms omega_value
end R5Pos.Zeta
