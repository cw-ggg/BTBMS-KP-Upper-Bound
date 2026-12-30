import R5PosLimitPile
/-! 单步导数与 ω 步共同导数的局部增长。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace R5Pos.Limit
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep Zeta
open scoped Ordinal
open OrdinalBridge.TbmsLower (phi phi_normal phi_pos_eq lower)
variable {x a b y h : Expr} {c : Column} {n v i j k : ℕ} {w : GlobalWO} {θ : Ordinal.{0}}

theorem witness (e : Lift w θ i a) (pre : a.columns <+: b.columns) (s : Solid b)
    (l : b.columns.length = k*2+(slot i+1)) (z : BTBMS.Std) (p : Path (Zeta.control i b) (enc z.val)) :
    ∃ t : BTBMS.Std, enc t.val = Zeta.control i b ∧ rk w t ≤ rk w z ∧ phi θ (rk w t) = rk w t := by
  obtain ⟨v,g,h⟩ := (generated_iff _).mp (generated (generated_of_std z.property) p)
  exact ⟨⟨v,g⟩, h,path_le w _ _ (by change Path (enc v) _;rw [h];exact p), fixed e pre s l _ h⟩

theorem lower_bound (w : GlobalWO) (u t : BTBMS.Std) (pre : (enc u.val).columns <+: b.columns)
    (e : enc t.val = Zeta.control i b) : Order.succ (rk w u) ≤ rk w t := by
  apply Order.succ_le_iff.mpr
  apply strict_prefix
  · rw [e];exact pre.trans (List.prefix_append ..)
  rw [e]
  intro h
  have g := congrArg (fun x : Expr => x.columns.length) h
  simp only [Zeta.control,Expr.columns,List.length_append,List.length_singleton] at g
  have := pre.length_le;omega

theorem extend (e : Lift w θ i a) (p : a.columns <+: b.columns) : Lift w θ i b :=
  fun t => e (p.trans t)

theorem promote (e : Lift w θ i b) (s : Solid b) (l : b.columns.length = slot j+1)
    (ij : i ≤ j) (d : Column) : Lift w (θ+1) (j+1) ((Zeta.control i b).snoc d) := by
  have pos : θ+1 ≠ 0 := (Order.lt_succ θ).ne_bot
  apply lift_of_marker pos
  · intro z hz
    obtain ⟨t,_,hi,fp⟩ := witness e (List.prefix_refl _) s (k:=j-i) (by unfold slot at *;omega) z
      (R4Prefix.columns (generated_of_std z.property) (by rw [hz];exact List.prefix_append ..))
    rw [phi_pos_eq pos,Ordinal.derivFamily_zero]
    exact family (fun _ h => ⟨_,bot_le,hi,OrdinalBridge.TbmsLower.Ladder.fixed_lower fp
      (Order.lt_succ_iff.mp h)⟩) pos
  intro u z pre p hz
  have g := generated_of_std z.property
  rw [hz] at g
  have len : b.columns.length+1 = slot (j+1) := by unfold slot at *;omega
  obtain ⟨v,h,sv,r,t⟩ := reach p len pre g
  have hv : b.columns <+: v.columns :=
    (((List.prefix_append ..).trans (List.prefix_append ..)).trans pre).trans h
  have v0 : v.columns.length = (v.columns.length/2-i-2)*2+(slot i+1) := by
    have := hv.length_le;unfold slot at *;omega
  obtain ⟨y,ey,hi,fp⟩ := witness e hv sv v0 z (by
    rw [hz];exact (R4Prefix.columns (generated g t) (List.prefix_append ..)).trans t)
  exact family (fun _ h0 => ⟨_,lower_bound w u y h ey,hi,OrdinalBridge.TbmsLower.Ladder.fixed_lower fp
    (Order.lt_succ_iff.mp h0)⟩) pos

#print axioms promote
end R5Pos.Limit
