import R5PosEnumCopy
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
noncomputable section
namespace R5Pos.Enum
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep Zeta
open scoped Ordinal
variable {F : Base}
variable {x a b y h : Expr} {c : Column} {n v i j k : ℕ} {w : GlobalWO} {θ : Ordinal.{0}}

open Fork (handle token chunk chunk_solid two)
open Diag (ctrl)
open OrdinalBridge.TbmsLower.Beyond (diag diag_normal)

theorem cap_fixed (w : GlobalWO) (pre : (handle n).columns <+: b.columns) (s : Solid b)
    (l : b.columns.length+1=slot i) (z : BTBMS.Std) (e : enc z.val = Fork.cap i b) :
    diag (rk w z) = rk w z :=
  Fork.fixed w (fun m => by intro _ _;exact Fork.initial w pre l (Vertical.image (slot i+1) m)) s l e

theorem gamma_lift (w : GlobalWO) (pre : (handle n).columns <+: b.columns) (s : Solid b)
    (l : b.columns.length+1=slot i) : Lift gammaBase.fn w i (Fork.cap i b) := by
  apply lift_of_marker gammaBase.normal (next:=Ordinal.nfp diag)
    (Ordinal.nfp_monotone diag_normal.monotone) (Ordinal.deriv_succ _)
  · intro z e
    change Ordinal.deriv diag 0 ≤ _
    rw [Ordinal.deriv_zero_right]
    exact Ordinal.nfp_le_fp diag_normal.monotone bot_le (cap_fixed w pre s l z e).le
  intro u z q p e
  have g := generated_of_std z.property
  rw [e] at g
  obtain ⟨a,k,h,t,r,v⟩ := shift_cap p l q g
  obtain ⟨x,gx,ex⟩ := (generated_iff _).mp (generated g v)
  let y : BTBMS.Std := ⟨x,gx⟩
  have ey : enc y.val = Fork.cap k a := ex
  have hb : b.columns <+: a.columns := (((List.prefix_append ..).trans (List.prefix_append ..)).trans q).trans h
  have fp := cap_fixed w (pre.trans hb) t r y ey
  have lo : rk w u < rk w y := by
    apply strict_prefix
    · rw [ey];exact h.trans ((List.prefix_append ..).trans (List.prefix_append ..))
    rw [ey];intro eq
    have u0 := congrArg (fun b : Expr => b.columns.length) eq
    simp only [Fork.cap,ctrl,Expr.columns,List.length_append,List.length_singleton] at u0
    have := h.length_le;omega
  exact (Ordinal.nfp_le_fp diag_normal.monotone (Order.succ_le_iff.mpr lo) fp.le).trans
    (path_le w y z (by rw [ey,e];exact v))

theorem tower_fixed (w : GlobalWO) (pre : (handle n).columns <+: b.columns) (s : Solid b)
    (l : b.columns.length+1=slot i) (z : BTBMS.Std) (e : enc z.val = double i (Fork.cap i b)) (j : ℕ) :
    familyD j (rk w z) = rk w z := by
  exact double_fixed stage (fun _ => rfl) 1 (gamma_lift w pre s l) (solid_cap i s) l z e j

theorem joint_lift (w : GlobalWO) (n : ℕ) : Lift joint w 0 (seed n) := by
  apply lift_of_marker (Ordinal.isNormal_derivFamily familyD) (next:=Ordinal.nfpFamily familyD) _
    (Ordinal.derivFamily_succ _)
  · intro z e
    rw [Ordinal.derivFamily_zero]
    exact Ordinal.nfpFamily_le_fp (fun j => (stage j).continuous.monotone) bot_le (fun j => (seed_fixed w e j).le)
  · intro u z q p e
    have g := generated_of_std z.property
    rw [e] at g
    obtain ⟨a,k,h,t,r,v⟩ := shift_seed p q g
    obtain ⟨x,gx,ex⟩ := (generated_iff _).mp (generated g v)
    let y : BTBMS.Std := ⟨x,gx⟩
    have ey : enc y.val = double k (Fork.cap k a) := ex
    have hb : (handle n).columns <+: a.columns := ((List.prefix_append ..).trans q).trans h
    have fp := tower_fixed w hb t r y ey
    have lo : rk w u < rk w y := by
      apply strict_prefix
      · rw [ey];exact h.trans (((List.prefix_append ..).trans (List.prefix_append ..)).trans (List.prefix_append ..))
      rw [ey];intro eq
      have u0 := congrArg (fun b : Expr => b.columns.length) eq
      simp only [double,Fork.cap,ctrl,Expr.columns,List.length_append,List.length_singleton] at u0
      have := h.length_le;omega
    exact (Ordinal.nfpFamily_le_fp (fun j => (stage j).continuous.monotone) (Order.succ_le_iff.mpr lo)
      (fun j => (fp j).le)).trans (path_le w y z (by rw [ey,e];exact v))
  intro u v l
  exact Ordinal.nfpFamily_le_fp (fun j => (stage j).continuous.monotone) (l.trans (Ordinal.le_nfpFamily _ _))
    (fun j => (Ordinal.nfpFamily_fp (f:=familyD) (i:=j) (stage j).continuous _).le)

#print axioms joint_lift
end R5Pos.Enum
