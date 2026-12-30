import R5PosDiagDown
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace R5Pos.Diag
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep Zeta Limit
open scoped Ordinal
open OrdinalBridge.TbmsLower (phi phi_normal phi_pos_eq lower)
variable {x a b y h : Expr} {c : Column} {m n v i j k r q : ℕ} {w : GlobalWO} {θ : Ordinal.{0}}

/-- 第 k 层高度的单列增长估计对任意旧根和任意正头数都成立。 -/
def Gain (w : GlobalWO) (k : ℕ) := ∀ {θ : Ordinal.{0}} {i j : ℕ} {b : Expr},
    Lift w θ i b → Solid b → b.columns.length+1 = slot j → i < j → ∀ m : ℕ,
    Lift w (θ+ω^(k : Ordinal.{0})) j (pack (slot i) (slot j) k (m+1) b)

noncomputable def unit (k : ℕ) := (ω : Ordinal.{0})^(k : Ordinal.{0})

theorem supply (ih : Gain w k) (e : Lift w θ i b) (s : Solid b) (l : b.columns.length+1 = slot j)
    (ij : i < j) (g : Generated (pack (slot i) (slot j) (k+1) 1 b)) (n m : ℕ) :
    ∃ u v h, Lift w (θ+unit k*n) u v ∧ Solid v ∧ b.columns <+: v.columns ∧
      v.columns.length+1 = slot h ∧ u < h ∧ Path (pack (slot u) (slot h) k (m+2) v)
        (pack (slot i) (slot j) (k+1) 1 b) := by
  induction n generalizing m with
  | zero =>
    rw [Nat.cast_zero,mul_zero,add_zero]
    exact ⟨i,b,j,e,s,List.prefix_refl _,l,ij,.single ⟨by simp [pack],m+1,
      Diag.start (by simp [ctrl,Expr.columns,l]) _ _⟩⟩
  | succ n rec =>
    obtain ⟨u,v,h,y,t,p,r,f,z⟩ := rec (m+1)
    rw [Nat.cast_succ,mul_add,mul_one,←add_assoc]
    refine ⟨h,pack (slot u) (slot h) k (m+2) v,h+1,ih y t r f (m+1),bp t _ _ _ _,
      (p.trans (List.prefix_append ..)).trans (List.prefix_append ..),?_,by omega,?_⟩
    · simp only [pack,ctrl,Expr.columns,List.length_append,List.length_singleton,r,slot];omega
    have a := Diag.descend r (.inl (by omega)) (by omega) (generated g z)
    rw [show slot h+2=slot (h+1) by unfold slot;omega] at a
    exact a.trans z

theorem bound (ih : Gain w k) (e : Lift w θ i b) (s : Solid b) (l : b.columns.length+1 = slot j)
    (ij : i < j) (m : ℕ) (z : BTBMS.Std) (p : Path (pack (slot i) (slot j) (k+1) (m+1) b) (enc z.val))
    {r : Ordinal.{0}} (lo : ∀ (t : BTBMS.Std) (v : Expr) (u : ℕ), b.columns <+: v.columns →
      enc t.val = Zeta.control u v → r ≤ rk w t) :
    Ordinal.nfpFamily (lower (θ+unit (k+1))) r ≤ rk w z := by
  have q := (Diag.first (generated (generated_of_std z.property) p)).trans p
  have g := generated (generated_of_std z.property) q
  apply family _ ((Ordinal.opow_pos _ Ordinal.omega0_pos).trans_le le_add_self).ne'
  intro d hd
  rw [Nat.cast_succ,←Order.succ_eq_add_one,Ordinal.opow_succ] at hd
  have eq : unit k * ω = ⨆ n : ℕ, unit k * n := by rw [←Ordinal.mul_iSup,Ordinal.iSup_natCast]
  change d < θ + unit k * ω at hd
  rw [eq,Ordinal.add_iSup,Ordinal.lt_iSup_iff] at hd
  obtain ⟨n,hn⟩ := hd
  obtain ⟨u,v,h,y,t,pr,r,f,a⟩ := Diag.supply ih e s l ij g n 0
  have len : v.columns.length = (h-u-1)*2+(slot u+1) := by unfold slot at *;omega
  obtain ⟨o,ey,hi,fp⟩ := witness y (List.prefix_refl _) t len z
    (((R4Prefix.columns (generated g a) (List.prefix_append ..)).trans a).trans q)
  exact ⟨_,lo o v u pr ey,hi,OrdinalBridge.TbmsLower.Ladder.fixed_lower fp hn.le⟩

theorem gain (w : GlobalWO) (k : ℕ) : Gain w k := by
  induction k with
  | zero =>
    intro θ i j b e s l ij m
    cases j with
    | zero => omega
    | succ j =>
      rw [Nat.cast_zero,Ordinal.opow_zero]
      exact promote (j:=j) e s (by unfold slot at *;omega) (by omega) _
  | succ k ih =>
    intro θ i j b e s l ij m
    have pos : θ+unit (k+1) ≠ 0 := ((Ordinal.opow_pos _ Ordinal.omega0_pos).trans_le le_add_self).ne'
    apply lift_of_marker pos
    · intro z hz
      rw [phi_pos_eq pos,Ordinal.derivFamily_zero]
      exact bound ih e s l ij m z (by rw [hz]) (fun _ _ _ _ _ => bot_le)
    intro u z pre p hz
    have g := generated_of_std z.property
    rw [hz] at g
    obtain ⟨v,h,sv,r,t⟩ := reach (i:=i) p l pre g
    have hv : b.columns <+: v.columns :=
      (((List.prefix_append ..).trans (List.prefix_append ..)).trans pre).trans h
    have hv0 := hv.length_le
    let d := v.columns.length/2-1
    have lv : v.columns.length+1 = slot d := by unfold d;unfold slot at *;omega
    rw [moved,show slot j + (v.columns.length+1-slot j) = slot d by omega] at t
    exact bound ih (Limit.extend e hv) sv lv (by unfold slot at *;omega) m z (by rw [hz];exact t)
      (fun y _ _ a ey => lower_bound w u y (h.trans a) ey)

#print axioms gain
end R5Pos.Diag
