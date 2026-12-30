import R5PosClosureCopy
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 15000
noncomputable section
namespace R5Pos.Closure
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep Zeta
open scoped Ordinal
open Diag (ctrl)
open Fork (handle token)
open Vertical (image shift app col)
open Enum (Lift)
variable {x a b y h k : Expr} {c : Column} {m n v i j r q : ℕ} {w : GlobalWO} {θ α β : Ordinal.{0}}

def Gain (w : GlobalWO) (k : Expr) (α : Ordinal.{0}) := ∀ {θ : Ordinal.{0}} {i j : ℕ} {b : Expr},
    Lift (H θ).fn w i b → Solid b → b.columns.length+1 = slot j → i < j → ∀ m : ℕ,
    Lift (H (θ+ω^α)).fn w j (pack (slot i) (slot j) k (m+1) b)

def Cover (w : GlobalWO) (k : Expr) (α : Ordinal.{0}) := ∀ {θ : Ordinal.{0}} {i j : ℕ} {b : Expr},
    Lift (H θ).fn w i b → Solid b → b.columns.length+1 = slot j → i < j → ∀ (z : BTBMS.Std),
    Path (pack (slot i) (slot j) k 1 b) (enc z.val) → ∀ {u : Ordinal.{0}},
    (∀ (t : BTBMS.Std) (v : Expr) (r s : ℕ), b.columns <+: v.columns →
      enc t.val = Enum.cap r s v → u ≤ rk w t) →
    Ordinal.nfpFamily (lower (θ+ω^α)) u ≤ rk w z

theorem price (w : GlobalWO) (x t : BTBMS.Std) (pre : (enc x.val).columns <+: b.columns)
    (e : enc t.val = Enum.cap i j b) : Order.succ (rk w x) ≤ rk w t := by
  apply Order.succ_le_iff.mpr
  apply strict_prefix
  · rw [e];exact (pre.trans (List.prefix_append ..)).trans (List.prefix_append ..)
  rw [e];intro eq
  have u := congrArg (fun b : Expr => b.columns.length) eq
  simp only [Enum.cap,ctrl,Expr.columns,List.length_append,List.length_singleton] at u
  have := pre.length_le;omega

theorem gain (h : Cover w k α) : Gain w k α := by
  intro θ i j b e s l ij m
  have pos : θ+ω^α ≠ 0 := ((Ordinal.opow_pos _ Ordinal.omega0_pos).trans_le le_add_self).ne'
  rw [above pos]
  apply Enum.lift_of_marker (Ordinal.isNormal_derivFamily _) (next:=Ordinal.nfpFamily (lower (θ+ω^α))) _
    (Ordinal.derivFamily_succ _)
  · intro z hz
    rw [Ordinal.derivFamily_zero]
    have g := generated_of_std z.property
    rw [hz] at g
    exact h e s l ij z (by rw [hz];exact first g) (fun _ _ _ _ _ _ => bot_le)
  · intro u z pre p hz
    have g := generated_of_std z.property
    rw [hz] at g
    obtain ⟨v,d,t,sv,lv,jd,a⟩ := reach p l pre g
    have hv : b.columns <+: v.columns := by
      apply List.IsPrefix.trans _ (pre.trans t)
      simp only [pack,frame,ctrl,Expr.columns,List.append_assoc];exact List.prefix_append ..
    exact h (Enum.extend e hv) sv lv (ij.trans_le jd) z
      (by rw [hz];exact (first (generated g a)).trans a)
      (fun y _ _ _ f ey => price w u y (t.trans f) ey)
  intro u v l
  exact Ordinal.nfpFamily_le_fp (f:=lower (θ+ω^α)) (fun j => (H j.val).continuous.monotone) (l.trans (Ordinal.le_nfpFamily _ _))
    (fun j => (Ordinal.nfpFamily_fp (f:=lower (θ+ω^α)) (i:=j) (H j.val).continuous _).le)

theorem witness (e : Lift (H θ).fn w i b) (s : Solid b) (l : b.columns.length+1=slot j)
    (ij : i<j) (z : BTBMS.Std) (p : Path (pack (slot i) (slot j) k m b) (enc z.val)) :
    ∃ t : BTBMS.Std, enc t.val = Enum.cap i j b ∧ rk w t ≤ rk w z ∧ diag θ (rk w t) = rk w t := by
  have q : Path (Enum.cap i j b) (enc z.val) :=
    (R4Prefix.columns (generated (generated_of_std z.property) p) ((List.prefix_append ..).trans (List.prefix_append ..))).trans p
  obtain ⟨v,g,h⟩ := (generated_iff _).mp (generated (generated_of_std z.property) q)
  exact ⟨⟨v,g⟩,h,path_le w _ _ (by change Path (enc v) _;rw [h];exact q),Enum.local_fixed e s l ij h⟩

#print axioms gain
#print axioms witness
end R5Pos.Closure
