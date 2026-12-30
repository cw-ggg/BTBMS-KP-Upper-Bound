import R5PosDiagChain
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

def Gain (w : GlobalWO) (k : Expr) (α : Ordinal.{0}) := ∀ {θ : Ordinal.{0}} {i j : ℕ} {b : Expr},
    Lift w θ i b → Solid b → b.columns.length+1 = slot j → i < j → ∀ m : ℕ,
    Lift w (θ+ω^α) j (pack (slot i) (slot j) k (m+1) b)

def Cover (w : GlobalWO) (k : Expr) (α : Ordinal.{0}) := ∀ {θ : Ordinal.{0}} {i j : ℕ} {b : Expr},
    Lift w θ i b → Solid b → b.columns.length+1 = slot j → i < j → ∀ (z : BTBMS.Std),
    Path (pack (slot i) (slot j) k 1 b) (enc z.val) → ∀ {u : Ordinal.{0}},
    (∀ (t : BTBMS.Std) (v : Expr) (r : ℕ), b.columns <+: v.columns →
      enc t.val = Zeta.control r v → u ≤ rk w t) →
    Ordinal.nfpFamily (lower (θ+ω^α)) u ≤ rk w z

theorem gain {α : Ordinal.{0}} (h : Cover w k α) : Gain w k α := by
  intro θ i j b e s l ij m
  have pos : θ+ω^α ≠ 0 := ((Ordinal.opow_pos _ Ordinal.omega0_pos).trans_le le_add_self).ne'
  apply lift_of_marker pos
  · intro z hz
    rw [phi_pos_eq pos,Ordinal.derivFamily_zero]
    have g := generated_of_std z.property
    rw [hz] at g
    exact h e s l ij z (by rw [hz];exact Vertical.first g) (fun _ _ _ _ _ => bot_le)
  intro u z pre p hz
  have g := generated_of_std z.property
  rw [hz] at g
  obtain ⟨v,t,sv,r,a⟩ := reach (i:=i) p l pre g
  have hv : b.columns <+: v.columns :=
    (((List.prefix_append ..).trans (List.prefix_append ..)).trans pre).trans t
  have hv0 := hv.length_le
  let d := v.columns.length/2-1
  have lv : v.columns.length+1 = slot d := by unfold d;unfold slot at *;omega
  rw [moved,show slot j + (v.columns.length+1-slot j) = slot d by omega] at a
  exact h (Limit.extend e hv) sv lv (by unfold slot at *;omega) z
    (by rw [hz];exact (Vertical.first (generated g a)).trans a)
    (fun y _ _ f ey => lower_bound w u y (t.trans f) ey)
theorem supply {α : Ordinal.{0}} (gk : Generated k) (ih : Gain w k α) (e : Lift w θ i b) (s : Solid b) (l : b.columns.length+1 = slot j)
    (ij : i < j) (g : Generated (pack (slot i) (slot j) (k.snoc .nil) 1 b)) (n m : ℕ) :
    ∃ u v h, Lift w (θ+ω^α*n) u v ∧ Solid v ∧ b.columns <+: v.columns ∧
      v.columns.length+1 = slot h ∧ u < h ∧ Path (pack (slot u) (slot h) k (m+2) v)
        (pack (slot i) (slot j) (k.snoc .nil) 1 b) := by
  induction n generalizing m with
  | zero =>
    rw [Nat.cast_zero,mul_zero,add_zero]
    exact ⟨i,b,j,e,s,List.prefix_refl _,l,ij,.single ⟨by simp [pack],m+1,
      Vertical.start (by simp [ctrl,Expr.columns,l]) _ _⟩⟩
  | succ n rec =>
    obtain ⟨u,v,h,y,t,p,r,f,z⟩ := rec (m+1)
    rw [Nat.cast_succ,mul_add,mul_one,←add_assoc]
    refine ⟨h,pack (slot u) (slot h) k (m+2) v,h+1,ih y t r f (m+1),bp t _ _ _ _,
      (p.trans (List.prefix_append ..)).trans (List.prefix_append ..),?_,by omega,?_⟩
    · simp only [pack,ctrl,Expr.columns,List.length_append,List.length_singleton,r,slot];omega
    have a := Vertical.descend r (.inl (by omega)) gk (by omega) (generated g z)
    rw [show slot h+2=slot (h+1) by unfold slot;omega] at a
    exact a.trans z

theorem successor {α β : Ordinal.{0}} (gk : Generated k) (ih : Gain w k α) (l0 : β ≤ Order.succ α) :
    Cover w (k.snoc .nil) β := by
  intro θ i j b e s l ij z q u lo
  have g := generated (generated_of_std z.property) q
  apply family _ ((Ordinal.opow_pos _ Ordinal.omega0_pos).trans_le le_add_self).ne'
  intro d hd
  have h0 := hd.trans_le (add_le_add_right (Ordinal.opow_le_opow_right Ordinal.omega0_pos l0) _)
  rw [Ordinal.opow_succ] at h0
  have eq : ω^α * ω = ⨆ n : ℕ, ω^α * n := by rw [←Ordinal.mul_iSup,Ordinal.iSup_natCast]
  rw [eq,Ordinal.add_iSup,Ordinal.lt_iSup_iff] at h0
  obtain ⟨n,hn⟩ := h0
  obtain ⟨u,v,h,y,t,pr,r,f,a⟩ := supply gk ih e s l ij g n 0
  have len : v.columns.length = (h-u-1)*2+(slot u+1) := by unfold slot at *;omega
  obtain ⟨o,ey,hi,fp⟩ := witness y (List.prefix_refl _) t len z
    (((R4Prefix.columns (generated g a) (List.prefix_append ..)).trans a).trans q)
  exact ⟨_,lo o v u pr ey,hi,OrdinalBridge.TbmsLower.Ladder.fixed_lower fp hn.le⟩

#print axioms successor
end R5Pos.Vertical
