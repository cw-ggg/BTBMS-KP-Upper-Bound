import R5PosDiagSeedPath
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace R5Pos.Vertical
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep
open scoped Ordinal
open OrdinalBridge.TbmsLower (phi phi_normal phi_pos_eq lower)
variable {x a b y h : Expr} {c : Column} {m n v i j r q : ℕ} {k : Expr} {w : GlobalWO} {θ : Ordinal.{0}}
open Zeta (slot)
open Limit (Lift witness family reach lower_bound lift_of_marker)
open Diag (ctrl)

theorem uniform (w : GlobalWO) (n : ℕ) (z : BTBMS.Std) (hz : enc z.val = embed n (limitChild (n+3)))
    {α : Ordinal.{0}} (h : Order.succ α < rk w (point (n+2))) (pos : 0 < α) :
    Ordinal.nfpFamily (lower (1+ω^α)) (Order.succ (rk w (point (n+2)))) ≤ rk w z := by
  letI := w
  obtain ⟨a,ea⟩ := Ordinal.typein_surj BTBMS.Std.lt (h.trans (Ordinal.typein_lt_type _ _))
  obtain ⟨b,eb,fb⟩ := predecessor w a ea
  have nz : enc b.val ≠ .nil := fun r => pos.ne ((empty_rank w b r).symm.trans fb)
  have p := below w a (ea.trans_lt h)
  rw [eb] at p
  have q : Path (pack 1 3 (enc b.val) 2 (Diag.base n)) (embed n (limitChild (n+3))) :=
    (Relation.ReflTransGen.single (show Raw.Step _ (embed n ((enc b.val).snoc .nil)) from
      ⟨by simp [embed,pack],1,start (b:=ctrl 1 (Diag.base n)) rfl 1 _⟩)).trans p
  have t := descend (r:=3) rfl (.inr nz) (generated_of_std b.property) (by decide) (generated (big n) q)
  rw [←fb]
  apply cover_all w b (i:=0) (j:=1) (b:=embed n (enc b.val)) (Diag.general w n (image 4 (enc b.val)))
    (bp (solid_row (n+1) 0) _ _ _ _) rfl (by decide) z (by rw [hz];exact t.trans q)
  intro y _ _ f ey
  apply lower_bound w _ _ _ ey
  rw [show enc (point (n+2)).val = Diag.base n from enc_seed (n+3)]
  exact ((List.prefix_append ..).trans (List.prefix_append ..)).trans f

theorem add_one (w : GlobalWO) (h : θ < B w) : Order.succ θ < B w :=
  (Order.succ_le_iff.mpr (Diag.above θ)).trans_lt (Diag.strict w h)

theorem strict (w : GlobalWO) (lt : θ < B w) {a : Ordinal.{0}} (ha : a < B w) :
    Ordinal.nfpFamily (lower θ) (Order.succ a) < B w := by
  letI := w
  obtain ⟨n,h⟩ := large w (max_lt (add_one w (add_one w lt)) ha)
  have l : rk w (point (n+1)) < rk w (point (n+2)) :=
    (Ordinal.typein_lt_typein BTBMS.Std.lt).mpr (seed_strict (by omega : n+2<n+3))
  obtain ⟨u,v⟩ := max_lt_iff.mp (h.trans l)
  obtain ⟨z,g,e⟩ := (generated_iff _).mp (big n)
  have r := uniform w n ⟨z,g⟩ e u (Order.bot_lt_succ _)
  apply lt_of_le_of_lt _ (Ordinal.typein_lt_type BTBMS.Std.lt ⟨z,g⟩)
  apply le_trans _ r
  apply Ordinal.nfpFamily_le_fp (fun i => (phi_normal _).monotone)
    ((Order.succ_le_succ v.le).trans (Ordinal.le_nfpFamily _ _))
  intro i
  have h : i.val < 1+ω^Order.succ θ := (show i.val < θ from i.property).trans_le
    ((Order.le_succ θ).trans ((Ordinal.right_le_opow _ Ordinal.one_lt_omega0).trans le_add_self))
  exact (Ordinal.nfpFamily_fp (f:=lower (1+ω^Order.succ θ)) (i:=⟨_,h⟩) (phi_normal _) _).le

theorem closed (w : GlobalWO) (lt : θ < B w) {a : Ordinal.{0}} (ha : a < B w) : phi θ a < B w := by
  have q := strict w (add_one w lt) ha
  have u := Order.succ_le_iff.mp (Ordinal.le_nfpFamily (lower (Order.succ θ)) (Order.succ a))
  exact (((phi_normal θ).strictMono u).trans_eq (Ordinal.nfpFamily_fp (f:=lower (Order.succ θ))
    (i:=⟨θ,Order.lt_succ θ⟩) (phi_normal _) _)).trans q
theorem fixed_B (w : GlobalWO) (lt : θ < B w) : phi θ (B w) = B w := by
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

open OrdinalBridge.TbmsLower.Beyond (gamma diag diag_normal gamma_eq)

theorem pos (w : GlobalWO) : 0 < B w := by
  letI := w
  exact bot_le.trans_lt (Ordinal.typein_lt_type BTBMS.Std.lt (point 0))

theorem diagonal (w : GlobalWO) : phi (B w) 0 = B w := by
  refine le_antisymm ?_ diag_normal.strictMono.le_apply
  rw [phi_pos_eq (pos w).ne',Ordinal.derivFamily_zero]
  exact Ordinal.nfpFamily_le_fp (fun i => (phi_normal _).monotone) bot_le (fun i => (fixed_B w i.property).le)

theorem gamma_le (w : GlobalWO) {a : Ordinal.{0}} (ha : a < B w) : gamma a ≤ B w := by
  rw [gamma_eq]
  exact Ordinal.nfp_le_fp diag_normal.monotone (Order.succ_le_iff.mpr ha) (diagonal w).le

theorem stronger (w : GlobalWO) {a : Ordinal.{0}} (ha : a < B w) :
    Diag.ceiling a < phi (ω^ω) (Order.succ (Order.succ a)) ∧ phi (ω^ω) (Order.succ (Order.succ a)) < B w := by
  have t : ω < B w := by
    have p : 1 < B w := by simpa using add_one w (pos w)
    simpa using omega_power w p
  have h := omega_power w t
  refine ⟨?_,closed w h (add_one w (add_one w ha))⟩
  apply lt_of_le_of_lt _ ((phi_normal _).strictMono (Order.lt_succ (Order.succ a)))
  exact Ordinal.nfpFamily_le_fp (fun i => (phi_normal _).monotone) (phi_normal _).strictMono.le_apply
    (fun i => (OrdinalBridge.TbmsLower.phi_fp i.property).le)

#print axioms strict
#print axioms closed
#print axioms fixed_B
#print axioms diagonal
#print axioms gamma_le
#print axioms stronger
end R5Pos.Vertical
