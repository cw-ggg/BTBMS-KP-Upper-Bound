import R5PosLimitRaise
/-! 一个带高度的控制式覆盖所有有限次导数。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace R5Pos.Limit
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep Zeta
open scoped Ordinal
open OrdinalBridge.TbmsLower (phi phi_normal phi_pos_eq lower)
variable {x a b y h : Expr} {c : Column} {n v i j k : ℕ} {w : GlobalWO} {θ : Ordinal.{0}}

theorem start (m : ℕ) (l : b.columns.length = slot j+1) :
    Raw.fs (high i b) m = some (grouped i j b (m+1)) := by
  have e (k : ℕ) : TBMS.Floor.refine .nil (slot (j+1)) (List.replicate k .nil) = pile (slot (j+1)) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ',TBMS.Floor.refine,List.foldl_append,pile,←ih];rfl
  rw [high,show b.columns.length+1 = slot (j+1) by unfold slot at *;omega,
    show b.columns.length+2 = slot (j+1)+1 by unfold slot at *;omega]
  simp only [head,stair,Raw.fs,run,locate,Nat.zero_add]
  rw [show (Zeta.control i b).columns.length = slot (j+1) by
    simp only [Zeta.control,Expr.columns,List.length_append,List.length_singleton,l,slot];omega]
  simp [dropLast,e,grouped]

theorem supply (e : Lift w θ i b) (s : Solid b) (l : b.columns.length = slot j+1)
    (ij : i ≤ j) (g : Generated (high i b)) (n m : ℕ) :
    ∃ u v k, Lift w (θ+n) u v ∧ Solid v ∧ b.columns <+: v.columns ∧
      v.columns.length = slot k+1 ∧ u ≤ k ∧ Path (grouped u k v (m+2)) (high i b) := by
  induction n generalizing m with
  | zero =>
    rw [Nat.cast_zero,add_zero]
    exact ⟨i,b,j,e,s,List.prefix_refl _,l,ij,.single ⟨by simp [high],m+1,start _ l⟩⟩
  | succ n ih =>
    obtain ⟨u,v,k,h,t,p,r,f,q⟩ := ih (m+1)
    rw [Nat.cast_succ,←add_assoc]
    exact ⟨k+1,grouped u k v (m+2),k+1,promote h t r f _,grouped_solid _ _ _ t,
      (p.trans (List.prefix_append ..)).trans (List.prefix_append ..),grouped_len _ _ r,le_rfl,
      (descend r (generated g q)).trans q⟩

theorem high_bound (e : Lift w θ i b) (s : Solid b) (l : b.columns.length = slot j+1)
    (ij : i ≤ j) (z : BTBMS.Std) (p : Path (high i b) (enc z.val)) {r : Ordinal.{0}}
    (lo : ∀ (t : BTBMS.Std) (v : Expr) (u : ℕ), b.columns <+: v.columns →
      enc t.val = Zeta.control u v → r ≤ rk w t) :
    Ordinal.nfpFamily (lower (θ+ω)) r ≤ rk w z := by
  have g := generated (generated_of_std z.property) p
  apply family _ (by exact (Ordinal.omega0_pos.trans_le (le_add_self)).ne')
  intro d hd
  rw [←Ordinal.iSup_natCast,Ordinal.add_iSup,Ordinal.lt_iSup_iff] at hd
  obtain ⟨n,hn⟩ := hd
  obtain ⟨u,v,k,h,t,q,r,f,a⟩ := supply e s l ij g n 0
  have len : v.columns.length = (k-u)*2+(slot u+1) := by unfold slot at *;omega
  obtain ⟨y,ey,hi,fp⟩ := witness h (List.prefix_refl _) t len z
    (((R4Prefix.columns (generated g a) (List.prefix_append ..)).trans a).trans p)
  exact ⟨_,lo y v u q ey,hi,OrdinalBridge.TbmsLower.Ladder.fixed_lower fp hn.le⟩

theorem omega_step (e : Lift w θ i b) (s : Solid b) (l : b.columns.length = slot j+1)
    (ij : i ≤ j) : Lift w (θ+ω) (j+1) (high i b) := by
  have pos : θ+ω ≠ 0 := (Ordinal.omega0_pos.trans_le le_add_self).ne'
  apply lift_of_marker pos
  · intro z hz
    rw [phi_pos_eq pos,Ordinal.derivFamily_zero]
    exact high_bound e s l ij z (by rw [hz]) (fun _ _ _ _ _ => bot_le)
  intro u z pre p hz
  have g := generated_of_std z.property
  rw [hz] at g
  obtain ⟨v,h,sv,r,t⟩ := reach_high p (j:=j+1) (by unfold slot at *;omega) pre g
  have hv : b.columns <+: v.columns :=
    (((List.prefix_append ..).trans (List.prefix_append ..)).trans pre).trans h
  have hv0 := hv.length_le
  have lv : v.columns.length = slot (v.columns.length/2-2)+1 := by unfold slot at *;omega
  exact high_bound (extend e hv) sv lv (by unfold slot at *;omega) z (by rw [hz];exact t)
    (fun y _ _ q ey => lower_bound w u y (h.trans q) ey)

#print axioms omega_step
end R5Pos.Limit
