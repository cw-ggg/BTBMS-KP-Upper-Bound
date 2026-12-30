import R5PosLimitSeries
/-! 普通全型对所有低于 ω² 的层的全超限枚举封闭。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace R5Pos.Limit
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep Zeta
open scoped Ordinal
open OrdinalBridge.TbmsLower (phi phi_normal phi_pos_eq lower)
variable {x a b y h : Expr} {c : Column} {n v i j k : ℕ} {w : GlobalWO} {θ : Ordinal.{0}}

noncomputable def ceiling (a : Ordinal.{0}) := Ordinal.nfpFamily (lower (ω*ω)) (Order.succ a)

theorem above (a : Ordinal.{0}) : a < ceiling a := Order.succ_le_iff.mp (Ordinal.le_nfpFamily _ _)

theorem ceiling_fixed (a : Ordinal.{0}) (lt : θ < ω*ω) : phi θ (ceiling a) = ceiling a :=
  Ordinal.nfpFamily_fp (f:=lower (ω*ω)) (i:=⟨_,lt⟩) (phi_normal _) _

theorem strict (w : GlobalWO) {a : Ordinal.{0}} (ha : a < B w) : ceiling a < B w := by
  letI := w
  obtain ⟨n,h⟩ := large w ha
  have l : rk w (point (n+1)) < rk w (point (n+2)) :=
    (Ordinal.typein_lt_typein BTBMS.Std.lt).mpr (seed_strict (by omega : n+2<n+3))
  obtain ⟨z,g,e⟩ := (generated_iff _).mp (seed_std n)
  apply lt_of_le_of_lt _ (Ordinal.typein_lt_type BTBMS.Std.lt ⟨z,g⟩)
  apply family _ (mul_ne_zero Ordinal.omega0_ne_zero Ordinal.omega0_ne_zero)
  intro t ht
  have u : t < ω * (⨆ j : ℕ, (j : Ordinal.{0})) := by rw [Ordinal.iSup_natCast];exact ht
  rw [Ordinal.mul_iSup,Ordinal.lt_iSup_iff] at u
  obtain ⟨m,f⟩ := u
  obtain ⟨y,p,q,d⟩ := common w n ⟨z,g⟩ e m
  exact ⟨_,Order.succ_le_iff.mpr ((h.trans l).trans p),q,
    OrdinalBridge.TbmsLower.Ladder.fixed_lower d (f.le.trans le_add_self)⟩

theorem closed (w : GlobalWO) (lt : θ < ω*ω) {a : Ordinal.{0}} (ha : a < B w) : phi θ a < B w :=
  (((phi_normal _).strictMono (above a)).trans_eq (ceiling_fixed _ lt)).trans (strict w ha)

theorem omega_lt : (ω : Ordinal.{0}) < ω*ω := by
  simp

theorem omega_closed (w : GlobalWO) {a : Ordinal.{0}} (ha : a < B w) : phi ω a < B w :=
  closed w omega_lt ha

theorem fixed_B (w : GlobalWO) (lt : θ < ω*ω) : phi θ (B w) = B w := by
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
  exact Ordinal.iSup_le fun n => (closed w lt (Ordinal.typein_lt_type _ _)).le

theorem omega_fixed (w : GlobalWO) : phi ω (B w) = B w := fixed_B w omega_lt

theorem square_value (w : GlobalWO) : B w ∈ Set.range (phi (ω*ω)) := by
  rw [phi_pos_eq (mul_ne_zero Ordinal.omega0_ne_zero Ordinal.omega0_ne_zero),
    Ordinal.mem_range_derivFamily (f:=lower (ω*ω)) (fun i => phi_normal i)]
  exact fun i => fixed_B w i.property

theorem stronger (w : GlobalWO) {a : Ordinal.{0}} (ha : a < B w) :
    Zeta.threshold a < ceiling a ∧ ceiling a < B w := by
  have h := ceiling_fixed a omega_lt
  have r : Zeta.threshold a ≤ phi ω (Order.succ a) :=
    Ordinal.nfpFamily_le_fp (fun i => (phi_normal _).monotone) (phi_normal _).strictMono.le_apply
      (fun i => (OrdinalBridge.TbmsLower.phi_fp i.property).le)
  refine ⟨r.trans_lt (((phi_normal _).strictMono ?_).trans_eq h),strict w ha⟩
  have q := ceiling_fixed a (Ordinal.omega0_pos.trans omega_lt)
  rw [phi,if_pos rfl] at q
  have pos : 0 < ceiling a := bot_le.trans_lt (above a)
  have l : 1 < ceiling a := Ordinal.one_lt_omega0.trans_le ((Ordinal.left_le_opow _ pos).trans_eq q)
  have t := Ordinal.isPrincipal_add_omega0_opow (ceiling a)
  rw [q] at t
  exact t (above a) l

#print axioms stronger
#print axioms closed
#print axioms omega_fixed
#print axioms square_value
end R5Pos.Limit
